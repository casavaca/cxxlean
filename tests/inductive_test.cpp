// Unit tests for inductive declarations (inductive.cpp). Each test adds an
// `inductive` block after everything before it, then checks it with
// check_decl, as the main loop does. Each comment gives the Lean source.
//
// Only the types of a block are checked so far. A block whose types are
// right still ends in NotImplemented, for its constructors and recursor;
// that is what "accepted" means below.
#include <cstdio>
#include <cstdlib>

#include "../src/typecheck.hpp"

using namespace cxxlean;

namespace {

int failures = 0;

void check(bool ok, const char* what) {
  if (!ok) {
    std::printf("FAIL: %s\n", what);
    ++failures;
  }
}

}  // namespace

int main() {
  Export ex;
  ex.names.push_back(NameNode{});
  ex.levels.push_back(LevelNode{});
  TypeChecker tc(ex);
  Exprs& x = tc.exprs();
  Levels& lv = tc.levels();
  const Idx anon = 0;
  const Idx prop = x.sort(Levels::zero());
  const Idx type = x.sort(lv.succ(Levels::zero()));
  auto pi = [&](Idx t, Idx b) { return x.binder(ExprKind::Pi, anon, t, b, BinderInfo::Default); };

  auto mk_name = [&](const char* s) {
    ex.strings.push_back(s);
    ex.names.push_back(NameNode{NameKind::Str, 0, ex.strings.size() - 1});
    return static_cast<Idx>(ex.names.size() - 1);
  };
  auto add_decl = [&](Decl d) {
    const uint32_t i = static_cast<uint32_t>(ex.decls.size());
    ex.decl_by_name[d.name] = i;
    ex.decls.push_back(std::move(d));
    return i;
  };

  // axiom Nat : Type
  Decl nat;
  nat.name = mk_name("Nat");
  nat.type = type;
  add_decl(nat);
  const Idx Nat = x.constant(nat.name, {});

  // A universe parameter u.
  const Idx u_name = mk_name("u");
  ex.levels.push_back(LevelNode{LevelKind::Param, u_name});
  const Idx u = static_cast<Idx>(ex.levels.size() - 1);

  // One inductive type of a block: its type, numParams and numIndices.
  struct Ty {
    Idx type;
    uint32_t nparams, nindices;
    std::vector<Idx> lparams = {};
  };
  // Adds the block and checks it, as check_decl does when it reaches the
  // block's first type. "accepted": the types passed (see the top).
  auto accepted = [&](std::vector<Ty> tys) {
    const uint32_t block = static_cast<uint32_t>(ex.blocks.size());
    InductBlock b;
    for (const Ty& t : tys) {
      Decl d;
      d.kind = DeclKind::Induct;
      d.name = mk_name("I");
      d.lparams = t.lparams;
      d.type = t.type;
      d.num_params = t.nparams;
      d.num_indices = t.nindices;
      d.block = block;
      b.types.push_back(add_decl(d));
    }
    ex.blocks.push_back(b);
    try {
      tc.check_decl(b.types[0]);
    } catch (const NotImplemented&) {
      return true;
    } catch (const KernelError&) {
      return false;
    }
    return true;
  };

  // --- one type ----------------------------------------------------------------
  // inductive Nat : Type
  check(accepted({{type, 0, 0}}), "Nat : Type");
  // inductive List (α : Type) : Type
  check(accepted({{pi(type, type), 1, 0}}), "List : (α : Type) → Type, one parameter");
  // inductive Vec (α : Type) : Nat → Type
  const Idx vec = pi(type, pi(Nat, type));
  check(accepted({{vec, 1, 1}}), "Vec : (α : Type) → Nat → Type, one parameter, one index");
  // inductive Eq.{u} {α : Sort u} (a : α) : α → Prop
  const Idx eq = pi(x.sort(u), pi(x.bvar(0), pi(x.bvar(1), prop)));
  check(accepted({{eq, 2, 1, {u_name}}}), "Eq : (α : Sort u) → α → α → Prop, two parameters, one index");

  // The numbers must fit the type.
  check(!accepted({{vec, 1, 2}}), "Vec declared with two indices: it has one");
  check(!accepted({{vec, 1, 0}}), "Vec declared with no index: it has one");
  check(!accepted({{vec, 3, 0}}), "Vec declared with three parameters: it has two binders");

  // The type must end in a Sort.
  // inductive I : Nat → Nat
  check(!accepted({{pi(Nat, Nat), 0, 1}}), "I : Nat → Nat does not end in a Sort");

  // The type must be well typed.
  check(!accepted({{eq, 2, 1}}), "Eq without declaring u: Sort u in its type");

  // The type may be a definition that unfolds to a Pi.
  // def F : Type 1 := Nat → Type;  inductive I : F
  Decl f;
  f.kind = DeclKind::Def;
  f.name = mk_name("F");
  f.type = x.sort(lv.succ(lv.succ(Levels::zero())));
  f.value = pi(Nat, type);
  add_decl(f);
  check(accepted({{x.constant(f.name, {}), 0, 1}}), "I : F, with F := Nat → Type: one index");

  // --- mutual blocks -----------------------------------------------------------
  // mutual inductive A (α : Type) : Type;  inductive B (α : Type) : Type end
  check(accepted({{pi(type, type), 1, 0}, {pi(type, type), 1, 0}}), "A, B with the same parameter (α : Type)");
  check(!accepted({{pi(type, type), 1, 0}, {pi(prop, type), 1, 0}}), "A (α : Type), B (α : Prop): parameters differ");
  check(!accepted({{pi(type, type), 1, 0}, {pi(type, type), 0, 1}}), "A with one parameter, B with none");
  check(!accepted({{type, 0, 0}, {prop, 0, 0}}), "A : Type, B : Prop: different universes");
  check(!accepted({{x.sort(u), 0, 0, {u_name}}, {x.sort(u), 0, 0}}), "A.{u}, B: different universe parameters");
  // Indices may differ: Ev, Od : Nat → Prop (mutual), or A : Nat → Type, B : Type.
  check(accepted({{pi(Nat, type), 0, 1}, {type, 0, 0}}), "A : Nat → Type, B : Type: indices may differ");

  if (failures) return EXIT_FAILURE;
  std::printf("inductive_test: all passed\n");
  return EXIT_SUCCESS;
}
