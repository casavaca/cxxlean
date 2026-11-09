// Unit tests for recursors (inductive.cpp, sections 6 to 8).
//
// Also iota, which computes with the recursors (whnf.cpp).
//
// The input is Lean's own output: tests/lean/Recursors.lean, exported to
// tests/lean/recursors.ndjson by tests/lean/export.sh. Lean's recursors are
// right by definition, so the file must be accepted. Then each test spoils
// one thing in a fresh copy, the way a forged export would, and the file
// must be rejected for it.
#include <fcntl.h>
#include <unistd.h>

#include <cstdio>
#include <cstdlib>
#include <functional>
#include <string>

#include "../src/typecheck.hpp"

using namespace cxxlean;

namespace {

int failures = 0;
const char* path = nullptr;

void check(bool ok, const std::string& what) {
  if (!ok) {
    std::printf("FAIL: %s\n", what.c_str());
    ++failures;
  }
}

Decl& decl(Export& ex, const std::string& name) {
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
      tc.check_decl(i);
    } catch (const KernelError& e) {
      return e.what();
    } catch (const NotImplemented& e) {
      return std::string("declined: ") + e.what();
    }
  }
  return "";
}

// The file with `spoil` applied is rejected, and the message has `why`.
void rejected(const std::string& what, const std::string& why, const std::function<void(Export&)>& spoil) {
  const std::string v = verdict(spoil);
  check(v.find(why) != std::string::npos, what + ": got \"" + v + "\"");
}

}  // namespace

int main(int argc, char** argv) {
  if (argc != 2) {
    std::printf("usage: recursor_test tests/lean/recursors.ndjson\n");
    return 1;
  }
  path = argv[1];

  // Lean's recursors: every one is what the kernel generates.
  const std::string ok = verdict([](Export&) {});
  check(ok.empty(), "Lean's recursors are accepted: got \"" + ok + "\"");

  // --- the numbers and flags (sections 7, 8) ---------------------------------
  // MyNat is no K target: one constructor too many, and not a Prop.
  rejected("MyNat.rec claims K", "or k differ", [](Export& ex) { decl(ex, "MyNat.rec").k = true; });
  // MyEq is one: a Prop with one constructor, refl, without fields.
  rejected("MyEq.rec denies K", "or k differ", [](Export& ex) { decl(ex, "MyEq.rec").k = false; });
  rejected("Forest.rec forgets Tree.node's minor premise", "numMinors",
           [](Export& ex) { --decl(ex, "Forest.rec").num_minors; });

  // --- large elimination (section 7) -----------------------------------------
  // Or.rec.{u}: two constructors, and which one would leak.
  rejected("MyOr.rec claims Sort u", "universe parameters should be those of the inductive type",
           [](Export& ex) {
             Decl& r = decl(ex, "MyOr.rec");
             r.lparams.insert(r.lparams.begin(), decl(ex, "MyEq.rec").lparams[0]);
           });
  // Exists.rec.{u}: the witness would leak.
  rejected("MyExists.rec claims Sort u", "universe parameters should be those of the inductive type",
           [](Export& ex) {
             Decl& r = decl(ex, "MyExists.rec");
             r.lparams.insert(r.lparams.begin(), decl(ex, "MyEq.rec").lparams[0]);
           });
  // And.rec without its u: And may eliminate into any Sort, and Lean says so.
  rejected("MyAnd.rec drops its Sort u", "a new one for the motive",
           [](Export& ex) { decl(ex, "MyAnd.rec").lparams.erase(decl(ex, "MyAnd.rec").lparams.begin()); });
  // Box2.mk's n shows in the type, so Box2 eliminates anywhere.
  rejected("Box2.rec drops its Sort u", "a new one for the motive",
           [](Export& ex) { decl(ex, "Box2.rec").lparams.erase(decl(ex, "Box2.rec").lparams.begin()); });

  // --- the type (section 6) ----------------------------------------------------
  // Tree.rec and Forest.rec share steps 1 to 3 and differ in 4 to 6.
  rejected("Tree.rec with Forest.rec's type", "its type differs", [](Export& ex) {
    std::swap(decl(ex, "Tree.rec").type, decl(ex, "Forest.rec").type);
  });
  rejected("Inf.rec with the type of MyNat.rec", "its type differs",
           [](Export& ex) { decl(ex, "Inf.rec").type = decl(ex, "MyNat.rec").type; });

  // --- the rules (section 6) ---------------------------------------------------
  // Nat.rec … (succ n) = z would make iota compute anything.
  rejected("MyNat.rec's rules swapped", "its rule for MyNat.zero differs", [](Export& ex) {
    Decl& r = decl(ex, "MyNat.rec");
    std::swap(r.rules[0].rhs, r.rules[1].rhs);
  });
  rejected("MyNat.succ's rule with no fields", "its rule for MyNat.succ differs",
           [](Export& ex) { decl(ex, "MyNat.rec").rules[1].nfields = 0; });
  // Forest.cons's rule calls Tree.rec for its Tree field.
  rejected("Forest.cons's rule from List", "its rule for Forest.cons differs",
           [](Export& ex) { decl(ex, "Forest.rec").rules[1].rhs = decl(ex, "MyList.rec").rules[1].rhs; });
  rejected("Inf.rec with one rule", "one rule per constructor", [](Export& ex) { decl(ex, "Inf.rec").rules.pop_back(); });

  // --- which recursor ----------------------------------------------------------
  rejected("Ev's block without Od.rec", "no recursor for Od", [](Export& ex) {
    InductBlock& b = ex.blocks[decl(ex, "Ev").block];
    std::erase_if(b.recs, [&](uint32_t r) { return ex.name_to_string(ex.decls[r].name) == "Od.rec"; });
  });

  // --- iota (whnf.cpp) --------------------------------------------------------
  // The theorems at the end of Recursors.lean hold by computing recursors
  // (iota, K, structure eta); they are accepted above. With each other's
  // proofs swapped they prove something false, and the kernel must compute
  // far enough to see it. (A later theorem gets an earlier one's proof, so
  // that it refers to nothing declared after it.)
  rejected("1 + 1 = 2 proved by double 2 = 4's proof", "does not match", [](Export& ex) {
    decl(ex, "one_add_one").value = decl(ex, "double_two").value;
  });
  rejected("size = 2 proved by double 2 = 4's proof", "does not match", [](Export& ex) {
    decl(ex, "size_node").value = decl(ex, "double_two").value;
  });
  rejected("leftmost = 2 proved by double 2 = 4's proof", "does not match", [](Export& ex) {
    decl(ex, "leftmost_two").value = decl(ex, "double_two").value;
  });
  // Both sides are 2, and the proof is `rfl : 2 = 2`: still true.
  check(verdict([](Export& ex) { decl(ex, "leftmost_two").value = decl(ex, "size_node").value; }).empty(),
        "leftmost = 2 proved by size = 2's proof: both are rfl at 2");

  if (failures == 0) std::printf("recursor_test: all passed\n");
  return failures == 0 ? 0 : 1;
}
