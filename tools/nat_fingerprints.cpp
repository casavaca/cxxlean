// Prints the fingerprints (fingerprint.cpp) of the Nat functions the kernel
// computes with GMP, as lines of src/nat_fingerprints.inc. The input is an
// export of Lean's own Init for one Lean version; tools/nat_fingerprints.sh
// makes them.
//
// Usage: nat_fingerprints FILE.ndjson
#include <fcntl.h>
#include <unistd.h>

#include <cstdio>

#include "../src/typecheck.hpp"

using namespace cxxlean;

int main(int argc, char** argv) {
  if (argc != 2) {
    std::fprintf(stderr, "usage: nat_fingerprints FILE.ndjson\n");
    return 1;
  }
  const int fd = ::open(argv[1], O_RDONLY);
  Export ex;
  const ReadResult r = read_export(fd, ex);
  ::close(fd);
  if (r.verdict != Verdict::Accept) {
    std::fprintf(stderr, "read: %s\n", r.message.c_str());
    return 1;
  }
  TypeChecker tc(ex);
  for (GmpOp o : kGmpOps) {
    const char* op = gmp_name(o);
    uint32_t found = UINT32_MAX;
    for (uint32_t i = 0; i < ex.decls.size(); ++i)
      if (ex.name_to_string(ex.decls[i].name) == op) found = i;
    if (found == UINT32_MAX) {
      std::fprintf(stderr, "%s: not in the file\n", op);
      return 1;
    }
    std::printf("{\"%s\", \"%s\", \"%s\"},\n", op, ex.lean_version.c_str(), to_hex(tc.decl_fingerprint(DeclIdx{found})).c_str());
  }
  return 0;
}
