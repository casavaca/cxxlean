// Unit tests for nested inductive types (inductive.cpp, section 9).
//
// The input is Lean's own output: tests/lean/Nested.lean, exported to
// tests/lean/nested.ndjson by tests/lean/export.sh. It must be accepted; each
// spoiled copy must be rejected.
#include <cstdio>
#include <string>

#include "lean_fixture.hpp"

int main(int argc, char** argv) {
  if (argc != 2) {
    std::printf("usage: nested_test tests/lean/nested.ndjson\n");
    return 1;
  }
  path = argv[1];

  // Lean's recursors for Tree, T (nested in nested), U (one occurrence
  // twice), Rose α (a parameter) and P (nested in a structure), and
  // theorems that compute through Tree.rec_1.
  const std::string ok = verdict([](Export&) {});
  check(ok.empty(), "Lean's nested types are accepted: got \"" + ok + "\"");

  // --- the auxiliary recursors ------------------------------------------------
  // Tree.rec_1 is the recursor of the auxiliary member List Tree; its rules
  // are for List.nil and List.cons.
  rejected("Tree.rec_1 with its rules swapped", "its rule for List.nil differs", [](Export& ex) {
    Decl& r = decl(ex, "Tree.rec_1");
    std::swap(r.rules[0].rhs, r.rules[1].rhs);
  });
  rejected("Tree.rec_1 with the type of Tree.rec", "its type differs",
           [](Export& ex) { decl(ex, "Tree.rec_1").type = decl(ex, "Tree.rec").type; });
  // T has two auxiliary members, List (Option T) and Option T, in that
  // order: T.rec_1 and T.rec_2.
  rejected("T.rec_1 and T.rec_2 swapped", "its type differs",
           [](Export& ex) { std::swap(decl(ex, "T.rec_1").type, decl(ex, "T.rec_2").type); });
  // U uses List U twice, but has one auxiliary member for it: U.rec has
  // three motives (U, List U, Option U), not four.
  rejected("U.rec claiming four motives", "numMotives",
           [](Export& ex) { ++decl(ex, "U.rec").num_motives; });
  rejected("Tree's block without Tree.rec_1", "no recursor for Tree.rec_1", [](Export& ex) {
    InductBlock& b = ex.blocks[decl(ex, "Tree").block];
    std::erase_if(b.recs, [&](uint32_t r) { return ex.name_to_string(ex.decls[r].name) == "Tree.rec_1"; });
  });
  rejected("Tree claiming two nested occurrences", "numNested",
           [](Export& ex) { decl(ex, "Tree").num_nested = 2; });

  // --- iota through Tree.rec_1 ---------------------------------------------------
  rejected("size of node [] = 1 proved by the proof of size = 3", "does not match",
           [](Export& ex) { decl(ex, "size_one").value = decl(ex, "size_three").value; });

  if (failures == 0) std::printf("nested_test: all passed\n");
  return failures == 0 ? 0 : 1;
}
