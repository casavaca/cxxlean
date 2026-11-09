// Checks every declaration of an export with check_decl and tallies the
// outcomes by kind of declaration: ok, not implemented yet (by reason),
// kernel error, or crash. Unlike cxxlean, it goes on after an error. On a
// good export, kernel errors and crashes must be 0.
//
// Usage: infer_smoke FILE.ndjson
#include <fcntl.h>
#include <unistd.h>

#include <cstdio>
#include <chrono>
#include <cstdlib>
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
  static const char* const kKinds[] = {"axiom ", "def   ", "thm   ", "opaque", "quot  ", "induct", "ctor  ", "rec   "};
  // SMOKE_SLOW=1: print each declaration that takes over half a second or
  // makes over two million nodes, and each one that declines.
  const bool slow = std::getenv("SMOKE_SLOW") != nullptr;
  for (uint32_t i = 0; i < ex.decls.size(); ++i) {
    const Decl& d = ex.decls[i];
    const auto start = std::chrono::steady_clock::now();
    const size_t nodes = ex.exprs.size();
    if (slow) std::fprintf(stderr, "\r%u %s\033[K", i, ex.name_to_string(d.name).c_str());
    std::string outcome;
    try {
      tc.check_decl(i);
      outcome = "ok";
    } catch (const NotImplemented& n) {
      outcome = std::string("todo: ") + n.what();
      if (slow) std::fprintf(stderr, "\rTODO %s: %s\n", ex.name_to_string(d.name).c_str(), n.what());
    } catch (const KernelError& k) {
      outcome = "KERNEL ERROR";
      if (first_error.empty()) first_error = ex.name_to_string(d.name) + ": " + k.what();
    } catch (const std::exception& x) {
      outcome = std::string("CRASH: ") + x.what();
      if (slow) std::fprintf(stderr, "\rCRASH at %s, %zu nodes before it\n", ex.name_to_string(d.name).c_str(), nodes);
    }
    tally[std::string(kKinds[static_cast<int>(d.kind)]) + "  " + outcome]++;
    const double secs = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    if (slow && (secs > 0.5 || ex.exprs.size() - nodes > 2000000))
      std::fprintf(stderr, "\r%.1f s  %zu nodes  %s  %s\n", secs, ex.exprs.size() - nodes,
                   ex.name_to_string(d.name).c_str(), outcome.c_str());
  }

  for (const auto& [k, v] : tally) std::printf("%8d  %s\n", v, k.c_str());
  if (!first_error.empty()) std::printf("first kernel error: %s\n", first_error.c_str());
  std::printf("%zu decls, %zu exprs, %zu levels\n", ex.decls.size(), ex.exprs.size(), ex.levels.size());
  return 0;
}
