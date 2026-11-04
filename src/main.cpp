// cxxlean: a Lean 4 kernel checker for lean4export ndjson files.
//
// Usage: cxxlean [-v] [FILE]
// Reads FILE, or the file named by $IN, or stdin. Exit codes follow the
// Lean Kernel Arena: 0 accept, 1 reject, 2 decline, 3 internal error.
#include <fcntl.h>
#include <unistd.h>

#include <cerrno>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>

#include "export.hpp"

namespace {

int finish(cxxlean::Verdict v, const std::string& msg) {
  static const char* const kWords[] = {"accepted", "rejected", "declined", "error"};
  int code = static_cast<int>(v);
  std::fprintf(stderr, "%s%s%s\n", kWords[code], msg.empty() ? "" : ": ", msg.c_str());
  return code;
}

}  // namespace

int main(int argc, char** argv) {
  bool verbose = false;
  const char* path = nullptr;
  for (int i = 1; i < argc; ++i) {
    if (std::strcmp(argv[i], "-v") == 0) {
      verbose = true;
    } else if (argv[i][0] == '-' && argv[i][1] != '\0') {
      std::fprintf(stderr, "usage: cxxlean [-v] [FILE]\n");
      return 3;
    } else {
      path = argv[i];
    }
  }
  if (!path) {
    const char* in = std::getenv("IN");
    if (in && *in) path = in;
  }
  if (path && std::strcmp(path, "-") == 0) path = nullptr;

  int fd = 0;
  if (path) {
    fd = ::open(path, O_RDONLY);
    if (fd < 0)
      return finish(cxxlean::Verdict::Error, std::string("cannot open ") + path + ": " + std::strerror(errno));
    posix_fadvise(fd, 0, 0, POSIX_FADV_SEQUENTIAL);
  }

  cxxlean::Export ex;
  cxxlean::ReadResult r = cxxlean::read_export(fd, ex);
  if (path) ::close(fd);
  if (r.verdict != cxxlean::Verdict::Accept) {
    std::string msg = r.message;
    if (r.line) msg = "line " + std::to_string(r.line) + ": " + msg;
    return finish(r.verdict, msg);
  }
  if (verbose) {
    std::fprintf(stderr, "lean %s: %zu names, %zu levels, %zu exprs, %zu decls, %zu inductive blocks\n",
                 ex.lean_version.c_str(), ex.names.size(), ex.levels.size(), ex.exprs.size(),
                 ex.decls.size(), ex.blocks.size());
  }
  return finish(cxxlean::Verdict::Decline, "type checking is not implemented yet");
}
