// Unit tests for inductive declarations (inductive.cpp). Each test adds an
// `inductive` block after everything before it, then checks it with
// check_decl, as the main loop does. Each comment gives the Lean source.
//
// These blocks are built by hand and have no recursors, so their checks stop
// at "no recursor for I": "accepted" below means that the types and the
// constructors passed. Recursors are tested on Lean's own output, in
// recursor_test.cpp.
#include <cstdio>
#include <cstdlib>
#include <functional>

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
  const Idx prop = x.sort(Levels::zero());
  const Idx type = x.sort(lv.succ(Levels::zero()));
  auto pi = [&](Idx t, Idx b) { return x.binder(ExprKind::Pi, t, b, BinderInfo::Default); };

  auto mk_name = [&](const char* s) {
    ex.strings.push_back(s);
    ex.names.push_back(NameNode{NameKind::Str, NameIdx::Anonymous, ex.strings.size() - 1});
    return NameIdx{static_cast<uint32_t>(ex.names.size() - 1)};
  };
  auto add_decl = [&](Decl d) {
    const DeclIdx i{static_cast<uint32_t>(ex.decls.size())};
    ex.decl_by_name[d.name] = i;
    ex.decls.push_back(std::move(d));
    return i;
  };

  // axiom Nat : Type
  Decl nat;
  nat.name = mk_name("Nat");
  nat.type = Unchecked(type);
  add_decl(nat);
  const Idx Nat = x.constant(nat.name, {});

  // A universe parameter u.
  const NameIdx u_name = mk_name("u");
  ex.levels.push_back(LevelNode{LevelKind::Param, std::to_underlying(u_name)});
  const Idx u = static_cast<Idx>(ex.levels.size() - 1);

  // A constructor: its type, built from the Consts of the block's types
  // (I, or I and J in a mutual block), and its number of fields.
  struct Ctor {
    std::function<Idx(const std::vector<Idx>&)> type;
    uint32_t nfields;
  };
  // One inductive type of a block: its type, numParams, numIndices,
  // universe parameters and constructors.
  struct Ty {
    Idx type;
    uint32_t nparams, nindices;
    std::vector<NameIdx> lparams = {};
    std::vector<Ctor> ctors = {};
  };
  std::vector<Idx> last;  // the Consts of the last block's types
  std::string why;        // what the last accepted block declined on
  // Adds the block and checks it, as check_decl does when it reaches the
  // block's first type. "accepted": the types and constructors passed (see
  // the top).
  auto accepted = [&](std::vector<Ty> tys) {
    const uint32_t block = static_cast<uint32_t>(ex.blocks.size());
    InductBlock b;
    for (const Ty& t : tys) {
      Decl d;
      d.kind = DeclKind::Induct;
      d.name = mk_name("I");
      d.lparams = t.lparams;
      d.type = Unchecked(t.type);
      d.num_params = t.nparams;
      d.num_indices = t.nindices;
      d.block = block;
      b.types.push_back(add_decl(d));
    }
    last.clear();
    for (size_t t = 0; t < tys.size(); ++t) {
      std::vector<Idx> ls;
      for (NameIdx p : tys[t].lparams) ls.push_back(lv.param(p));
      last.push_back(x.constant(ex.decl(b.types[t]).name, ls));
    }
    for (size_t t = 0; t < tys.size(); ++t) {
      for (uint32_t c = 0; c < tys[t].ctors.size(); ++c) {
        Decl d;
        d.kind = DeclKind::Ctor;
        d.name = mk_name("I.mk");
        d.lparams = tys[t].lparams;
        d.type = Unchecked(tys[t].ctors[c].type(last));
        d.induct = ex.decl(b.types[t]).name;
        d.cidx = c;
        d.num_params = tys[t].nparams;
        d.num_fields = tys[t].ctors[c].nfields;
        d.block = block;
        const DeclIdx i = add_decl(d);
        b.ctors.push_back(i);
        ex.decl(b.types[t]).ctors.push_back(d.name);
      }
    }
    ex.blocks.push_back(b);
    try {
      tc.check_decl(b.types[0]);
    } catch (const NotImplemented& e) {
      why = e.what();
      return true;
    } catch (const KernelError& e) {
      return std::string(e.what()).rfind("no recursor for ", 0) == 0;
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
  f.type = Unchecked(x.sort(lv.succ(lv.succ(Levels::zero()))));
  f.value = Unchecked(pi(Nat, type));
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

  // --- constructors ------------------------------------------------------------
  // axiom z : Nat;  axiom s : Nat → Nat
  Decl zd;
  zd.name = mk_name("z");
  zd.type = Unchecked(Nat);
  add_decl(zd);
  const Idx z = x.constant(zd.name, {});
  Decl sd;
  sd.name = mk_name("s");
  sd.type = Unchecked(pi(Nat, Nat));
  add_decl(sd);
  const Idx s = x.constant(sd.name, {});
  auto app = [&](Idx f, std::vector<Idx> as) {
    for (Idx a : as) f = x.app(f, a);
    return f;
  };
  // A constructor type that does not mention the block.
  auto fixed = [](Idx t) { return [t](const std::vector<Idx>&) { return t; }; };

  // inductive Nat' : Type | zero : Nat' | succ : Nat' → Nat'
  check(accepted({{type, 0, 0, {}, {
      {[](auto& I) { return I[0]; }, 0},
      {[&](auto& I) { return pi(I[0], I[0]); }, 1}}}}),
        "Nat': zero, succ");
  // inductive List (α : Type) : Type | nil : List α | cons : α → List α → List α
  // Inside the constructor types, α is bvar 0 under one binder, bvar 1 under two.
  check(accepted({{pi(type, type), 1, 0, {}, {
      {[&](auto& I) { return pi(type, x.app(I[0], x.bvar(0))); }, 0},
      {[&](auto& I) {
         return pi(type, pi(x.bvar(0), pi(x.app(I[0], x.bvar(1)), x.app(I[0], x.bvar(2)))));
       }, 2}}}}),
        "List: nil, cons");
  const Idx List = last[0];
  // inductive Vec (α : Type) : Nat → Type
  //   | nil : Vec α z
  //   | cons : (n : Nat) → α → Vec α n → Vec α (s n)
  check(accepted({{vec, 1, 1, {}, {
      {[&](auto& I) { return pi(type, app(I[0], {x.bvar(0), z})); }, 0},
      {[&](auto& I) {
         // under α, n, a, v: α = bvar 3 … v = bvar 0
         return pi(type, pi(Nat, pi(x.bvar(1), pi(app(I[0], {x.bvar(2), x.bvar(1)}),
                                                  app(I[0], {x.bvar(3), x.app(s, x.bvar(2))})))));
       }, 3}}}}),
        "Vec: nil, cons, an inductive family");
  // inductive Eq.{u} {α : Sort u} (a : α) : α → Prop | refl : Eq a a
  check(accepted({{eq, 2, 1, {u_name}, {
      {[&](auto& I) { return pi(x.sort(u), pi(x.bvar(0), app(I[0], {x.bvar(1), x.bvar(0), x.bvar(0)}))); }, 0}}}}),
        "Eq: refl");
  // mutual
  //   inductive Ev : Nat → Prop | zero : Ev z | succ : (n : Nat) → Od n → Ev (s n)
  //   inductive Od : Nat → Prop | succ : (n : Nat) → Ev n → Od (s n)
  // end
  check(accepted({{pi(Nat, prop), 0, 1, {}, {
                      {[&](auto& I) { return x.app(I[0], z); }, 0},
                      {[&](auto& I) { return pi(Nat, pi(x.app(I[1], x.bvar(0)), x.app(I[0], x.app(s, x.bvar(1))))); }, 2}}},
                  {pi(Nat, prop), 0, 1, {}, {
                      {[&](auto& I) { return pi(Nat, pi(x.app(I[0], x.bvar(0)), x.app(I[1], x.app(s, x.bvar(1))))); }, 2}}}}),
        "Ev, Od: mutual, each using the other");

  // Universes (section 2).
  // inductive I : Type | mk : Type → I    -- holds a type
  check(!accepted({{type, 0, 0, {}, {{[&](auto& I) { return pi(type, I[0]); }, 1}}}}),
        "I : Type holding (β : Type): Type is in Type 1's list");
  // inductive I : Type 1 | mk : Type → I
  check(accepted({{x.sort(lv.succ(lv.succ(Levels::zero()))), 0, 0, {}, {{[&](auto& I) { return pi(type, I[0]); }, 1}}}}),
        "I : Type 1 holding (β : Type)");
  // inductive I : Prop | mk : Type → I    -- a proposition may hold anything
  check(accepted({{prop, 0, 0, {}, {{[&](auto& I) { return pi(type, I[0]); }, 1}}}}),
        "I : Prop holding (β : Type)");
  // inductive I : Type | mk : (Nat → Nat) → I
  check(accepted({{type, 0, 0, {}, {{[&](auto& I) { return pi(pi(Nat, Nat), I[0]); }, 1}}}}),
        "I : Type holding (f : Nat → Nat)");

  // Positivity (section 5). inductive I : Type | mk : <field> → I
  auto with_field = [&](std::function<Idx(Idx)> field) {
    return accepted({{type, 0, 0, {}, {{[&](auto& I) { return pi(field(I[0]), I[0]); }, 1}}}});
  };
  check(with_field([&](Idx I) { return pi(Nat, I); }), "(Nat → I): I only at the right");
  check(!with_field([&](Idx I) { return pi(I, I); }), "(I → I): takes an I in");
  check(!with_field([&](Idx I) { return pi(Nat, pi(I, I)); }), "(Nat → I → I): takes an I in");
  check(!with_field([&](Idx I) { return pi(pi(I, Nat), Nat); }), "((I → Nat) → Nat): I left of a left");
  // (List I): nested (section 9). The block gets an auxiliary member,
  // `List I`, whose constructors are List's with α := I.
  check(with_field([&](Idx I) { return x.app(List, I); }), "(List I): a nested inductive");
  // (n : Nat) → List ((fun _ => I) n): List's parameter uses the field n,
  // so there is no one type `List …` to copy.
  check(!with_field([&](Idx I) {
          const Idx f = x.binder(ExprKind::Lam, Nat, I, BinderInfo::Default);
          return pi(Nat, x.app(List, x.app(f, x.bvar(0))));
        }),
        "(n : Nat) → List ((fun _ => I) n): a nested parameter that uses a field");

  // The return type (section 3: parameters as they are).
  check(!accepted({{type, 0, 0, {}, {{fixed(Nat), 0}}}}), "mk : Nat, not returning I");
  check(!accepted({{pi(type, type), 1, 0, {}, {{[&](auto& I) { return pi(type, x.app(I[0], Nat)); }, 0}}}}),
        "List.nil : (α : Type) → List Nat: the parameter changed");
  check(!accepted({{pi(type, type), 1, 0, {}, {{[&](auto& I) { return pi(prop, x.app(I[0], x.bvar(0))); }, 0}}}}),
        "List.nil : (α : Prop) → …: the parameter's type differs from List's");
  // What the export says must fit.
  check(!accepted({{type, 0, 0, {}, {{[&](auto& I) { return pi(I[0], I[0]); }, 2}}}}),
        "succ : I → I declared with two fields");

  if (failures) return EXIT_FAILURE;
  std::printf("inductive_test: all passed\n");
  return EXIT_SUCCESS;
}
