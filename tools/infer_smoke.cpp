// Runs `infer` on the type and value of every declaration in an export and
// tallies the outcomes: inferred, not implemented yet (by reason), kernel
// error, or crash. On a good export, kernel errors and crashes must be 0.
//
// Usage: infer_smoke FILE.ndjson
#include <fcntl.h>
#include <unistd.h>

#include <cstdio>
#include <map>
#include <string>

#include "../src/typecheck.hpp"

using namespace cxxlean;

int main(int argc, char** argv) {
  if (argc != 2) {
    std::fprintf(stderr, "usage: infer_smoke FILE.ndjson\n");
    return 2;
  }
  int fd = ::open(argv[1], O_RDONLY);
  if (fd < 0) {
    std::perror(argv[1]);
    return 2;
  }
  Export ex;
  ReadResult r = read_export(fd, ex);
  ::close(fd);
  if (r.verdict != Verdict::Accept) {
    std::fprintf(stderr, "read: %s\n", r.message.c_str());
    return 2;
  }

  TypeChecker tc(ex);
  std::map<std::string, int> tally;
  std::string first_error;
  auto run = [&](const std::string& what, Idx e, const Decl& d) {
    std::string outcome;
    try {
      tc.infer(e);
      outcome = "ok";
    } catch (const NotImplemented& n) {
      outcome = std::string("todo: ") + n.what();
    } catch (const KernelError& k) {
      outcome = "KERNEL ERROR";
      if (first_error.empty()) first_error = ex.name_to_string(d.name) + ": " + k.what();
    } catch (const std::exception& x) {
      outcome = std::string("CRASH: ") + x.what();
    }
    tally[what + " " + outcome]++;
  };
  for (const Decl& d : ex.decls) {
    run("type ", d.type, d);
    if (d.value != kNone) run("value", d.value, d);
  }

  for (const auto& [k, v] : tally) std::printf("%8d  %s\n", v, k.c_str());
  if (!first_error.empty()) std::printf("first kernel error: %s\n", first_error.c_str());
  std::printf("%zu decls, %zu exprs, %zu levels\n", ex.decls.size(), ex.exprs.size(), ex.levels.size());
  return 0;
}
