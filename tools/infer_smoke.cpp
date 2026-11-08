// Runs `infer` on the type and value of every declaration in an export, and
// checks that the inferred type of each value is definitionally equal to the
// declared type. Tallies the outcomes: ok, not implemented yet (by reason),
// FALSE (def eq said no), kernel error, or crash. On a good export, kernel
// errors and crashes must be 0; FALSE must be 0 once def eq is complete.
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
  std::string first_error, first_false;
  // `step` returns false for a FALSE outcome.
  auto run = [&](const std::string& what, const Decl& d, auto step) {
    std::string outcome;
    try {
      outcome = step() ? "ok" : "FALSE";
      if (outcome == "FALSE" && first_false.empty()) first_false = ex.name_to_string(d.name);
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
    run("type ", d, [&] { tc.infer(d.type); return true; });
    if (d.value == kNone) continue;
    Idx t = kNone;
    run("value", d, [&] { t = tc.infer(d.value); return true; });
    if (t != kNone) run("check", d, [&] { return tc.is_def_eq(t, d.type); });
  }

  for (const auto& [k, v] : tally) std::printf("%8d  %s\n", v, k.c_str());
  if (!first_error.empty()) std::printf("first kernel error: %s\n", first_error.c_str());
  if (!first_false.empty()) std::printf("first FALSE: %s\n", first_false.c_str());
  std::printf("%zu decls, %zu exprs, %zu levels\n", ex.decls.size(), ex.exprs.size(), ex.levels.size());
  return 0;
}
