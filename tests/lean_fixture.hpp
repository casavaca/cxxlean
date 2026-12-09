// Helpers for the tests whose input is Lean's own output (tests/lean/): read
// the export, spoil it the way a forged one would, check it as main does.
#pragma once

#include <fcntl.h>
#include <unistd.h>

#include <cstdio>
#include <cstdlib>
#include <functional>
#include <string>
#include <vector>

#include "../src/typecheck.hpp"

using namespace cxxlean;

namespace {

int failures = 0;
const char* path = nullptr;  // the export, from argv[1]

void check(bool ok, const std::string& what) {
  if (!ok) {
    std::printf("FAIL: %s\n", what.c_str());
    ++failures;
  }
}

[[maybe_unused]] Decl& decl(Export& ex, const std::string& name) {
  for (Decl& d : ex.decls)
    if (ex.name_to_string(d.name) == name) return d;
  std::printf("no declaration %s\n", name.c_str());
  std::exit(1);
}

// Reads the file, applies `spoil`, checks every declaration as main does.
// Returns "" when accepted, else the first error.
std::string verdict(const std::function<void(Export&)>& spoil) {
  Export ex;
  const int fd = ::open(path, O_RDONLY);
  const ReadResult r = read_export(fd, ex);
  ::close(fd);
  if (r.verdict != Verdict::Accept) return "read: " + r.message;
  spoil(ex);
  TypeChecker tc(ex);
  for (uint32_t i = 0; i < ex.decls.size(); ++i) {
    try {
      tc.check_decl(DeclIdx{i});
    } catch (const KernelError& e) {
      return e.what();
    } catch (const NotImplemented& e) {
      return std::string("declined: ") + e.what();
    }
  }
  return "";
}

// Like verdict, but going on past declarations that decline, as main does:
// the first error ("" if none), and the names of the declarations that
// declined.
struct Outcome {
  std::string error;
  std::vector<std::string> declined;
  bool checked(const std::string& name) const {
    for (const std::string& d : declined)
      if (d == name) return false;
    return true;
  }
};
[[maybe_unused]] Outcome check_all(const std::function<void(Export&)>& spoil) {
  Outcome o;
  Export ex;
  const int fd = ::open(path, O_RDONLY);
  const ReadResult r = read_export(fd, ex);
  ::close(fd);
  if (r.verdict != Verdict::Accept) return {"read: " + r.message, {}};
  spoil(ex);
  TypeChecker tc(ex);
  for (uint32_t i = 0; i < ex.decls.size(); ++i) {
    try {
      tc.check_decl(DeclIdx{i});
    } catch (const KernelError& e) {
      o.error = e.what();
      return o;
    } catch (const NotImplemented&) {
      o.declined.push_back(ex.name_to_string(ex.decls[i].name));
    }
  }
  return o;
}

// The file with `spoil` applied is rejected, and the message has `why`.
void rejected(const std::string& what, const std::string& why, const std::function<void(Export&)>& spoil) {
  const std::string v = verdict(spoil);
  check(v.find(why) != std::string::npos, what + ": got \"" + v + "\"");
}

}  // namespace

