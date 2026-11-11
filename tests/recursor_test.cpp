// Unit tests for recursors (inductive.cpp, sections 6 to 8).
//
// Also iota, which computes with the recursors (whnf.cpp).
//
// The input is Lean's own output: tests/lean/Recursors.lean, exported to
// tests/lean/recursors.ndjson by tests/lean/export.sh. Lean's recursors are
// right by definition, so the file must be accepted. Then each test spoils
// one thing in a fresh copy, the way a forged export would, and the file
// must be rejected for it.
#include <cstdio>
#include <string>

#include "lean_fixture.hpp"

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
    std::erase_if(b.recs, [&](DeclIdx r) { return ex.name_to_string(ex.decl(r).name) == "Od.rec"; });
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

  // --- a constructor may not use itself ---------------------------------------
  // While a block's constructors are checked, its types are admitted and its
  // constructors are not. A projection of a Wrap needs Wrap.mk, so Wrap.mk's
  // type may not take one. Forged, with Wrap.rec and its rule to match:
  //   Wrap.mk : (fun (_ : Wrap → MyNat) => MyNat) (fun (y : Wrap) => y.1) → Wrap
  // It reduces to MyNat → Wrap; but the type of y.1 is read off the type of
  // Wrap.mk, the very one being checked.
  rejected("Wrap.mk's field type projects a Wrap", "invalid projection", [](Export& ex) {
    Exprs x(ex);
    Decl& mk = decl(ex, "Wrap.mk");
    Decl& rec = decl(ex, "Wrap.rec");
    const NameIdx wrap_name = decl(ex, "Wrap").name;
    const Idx wrap = x.constant(wrap_name, {});
    const Idx my_nat = x.binding_domain(mk.type.as_written());
    const Idx field = x.app(x.binder(ExprKind::Lam, x.arrow(wrap, my_nat), my_nat, BinderInfo::Default),
                            x.binder(ExprKind::Lam, wrap, x.proj(wrap_name, 0, x.bvar(0)), BinderInfo::Default));
    // `(a : MyNat) → b` or `fun (a : MyNat) => b`, with `field` for MyNat.
    auto with_field = [&](Idx e) {
      const auto [domain, body, info] = x.binder_of(e);
      return x.binder(x.kind(e), field, body, info);
    };
    mk.type = Unchecked(with_field(mk.type.as_written()));
    // Wrap.rec : {motive : Wrap → Sort u} → (mk : (a : MyNat) → motive (Wrap.mk a)) → …
    const auto [motive, t1, motive_info] = x.binder_of(rec.type.as_written());
    const auto [minor, t2, minor_info] = x.binder_of(t1);
    const Idx minor_f = with_field(minor);
    rec.type = Unchecked(x.binder(ExprKind::Pi, motive, x.binder(ExprKind::Pi, minor_f, t2, minor_info), motive_info));
    // Its rule: fun motive mk (a : MyNat) => mk a.
    const auto [r_motive, r1, r_motive_info] = x.binder_of(rec.rules[0].rhs.as_written());
    const auto [r_minor, r2, r_minor_info] = x.binder_of(r1);
    rec.rules[0].rhs = Unchecked(x.binder(ExprKind::Lam, r_motive,
                                          x.binder(ExprKind::Lam, minor_f, with_field(r2), r_minor_info), r_motive_info));
  });

  if (failures == 0) std::printf("recursor_test: all passed\n");
  return failures == 0 ? 0 : 1;
}
