// Unit tests for infer (infer_only mode) and whnf.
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

bool same_level(const Export& ex, Idx a, Idx b) {
  if (a == b) return true;
  const LevelNode &m = ex.levels[a], &n = ex.levels[b];
  if (m.kind != n.kind) return false;
  switch (m.kind) {
    case LevelKind::Zero: return true;
    case LevelKind::Param: return m.a == n.a;
    case LevelKind::Succ: return same_level(ex, m.a, n.a);
    default: return same_level(ex, m.a, n.a) && same_level(ex, m.b, n.b);
  }
}

// Structural equality, for the tests only.
bool same(const Export& ex, Idx a, Idx b) {
  if (a == b) return true;
  const ExprNode &m = ex.exprs[a], &n = ex.exprs[b];
  if (m.kind != n.kind) return false;
  switch (m.kind) {
    case ExprKind::BVar:
    case ExprKind::FVar: return m.a == n.a;
    case ExprKind::Sort: return same_level(ex, m.a, n.a);
    case ExprKind::App: return same(ex, m.a, n.a) && same(ex, m.b, n.b);
    case ExprKind::Lam:
    case ExprKind::Pi: return same(ex, m.a, n.a) && same(ex, m.b, n.b);
    default: return false;
  }
}

template <class E, class F>
bool throws(F f) {
  try {
    f();
  } catch (const E&) {
    return true;
  }
  return false;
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
  auto lam = [&](Idx t, Idx b) { return x.binder(ExprKind::Lam, t, b, BinderInfo::Default); };
  auto pi = [&](Idx t, Idx b) { return x.binder(ExprKind::Pi, t, b, BinderInfo::Default); };

  // Sort
  check(same(ex, tc.infer(prop), type), "Prop : Type");

  // Lam: fun (A : Prop) (a : A) => a  :  (A : Prop) → A → A
  // Inside the inner binder, A is bvar 1 and a is bvar 0.
  const Idx id_fun = lam(prop, lam(x.bvar(0), x.bvar(0)));
  check(same(ex, tc.infer(id_fun), pi(prop, pi(x.bvar(0), x.bvar(1)))), "type of the identity function");

  // App: (fun (A : Prop) (a : A) => a) P  :  P → P
  const Idx p = x.push_local(prop);
  check(same(ex, tc.infer(x.app(id_fun, p)), pi(p, p)), "applying it to P gives P → P");

  // Pi: (A : Prop) → A  :  Sort (imax 1 0)
  const Idx t = tc.infer(pi(prop, x.bvar(0)));
  check(x.kind(t) == ExprKind::Sort, "a Pi type is a Sort");
  const LevelNode l = ex.levels[x.sort_level(t)];
  check(l.kind == LevelKind::IMax && same_level(ex, l.a, lv.succ(Levels::zero())) && l.b == Levels::zero(),
        "its level is imax 1 0, built but not simplified");

  // Const: a declaration `Id.{u} : Sort u → Sort u`, used as `Id.{0}`.
  ex.strings.push_back("Id");
  ex.names.push_back(NameNode{NameKind::Str, NameIdx::Anonymous, 0});
  const NameIdx id_name{1};
  ex.strings.push_back("u");
  ex.names.push_back(NameNode{NameKind::Str, NameIdx::Anonymous, 1});
  const NameIdx u_name{2};
  ex.levels.push_back(LevelNode{LevelKind::Param, std::to_underlying(u_name)});
  const Idx u = static_cast<Idx>(ex.levels.size() - 1);
  Decl d;
  d.name = id_name;
  d.lparams = {u_name};
  d.type = Unchecked(pi(x.sort(u), x.sort(u)));
  ex.decls.push_back(d);
  ex.decl_by_name[id_name] = DeclIdx{0};
  check(same(ex, tc.infer(x.constant(id_name, {Levels::zero()})), pi(prop, prop)),
        "Id.{0} : Prop → Prop");
  check(throws<KernelError>([&] { tc.infer(x.constant(id_name, {})); }), "Id with no levels is rejected");
  check(throws<KernelError>([&] { tc.infer(x.constant(u_name, {})); }), "an unknown constant is rejected");

  check(throws<KernelError>([&] { tc.infer(x.bvar(0)); }), "a loose bvar is rejected");

  // --- whnf ----------------------------------------------------------------
  auto add_decl = [&](const char* s, DeclKind kind, std::vector<NameIdx> lparams, Idx type, Idx value) {
    ex.strings.push_back(s);
    ex.names.push_back(NameNode{NameKind::Str, NameIdx::Anonymous, ex.strings.size() - 1});
    const NameIdx name{static_cast<uint32_t>(ex.names.size() - 1)};
    Decl d;
    d.kind = kind;
    d.name = name;
    d.lparams = std::move(lparams);
    d.type = Unchecked(type);
    d.value = Unchecked(value);
    ex.decl_by_name[name] = DeclIdx{static_cast<uint32_t>(ex.decls.size())};
    ex.decls.push_back(d);
    return name;
  };

  // beta
  check(same(ex, tc.whnf(x.app(lam(prop, x.bvar(0)), p)), p), "beta: (fun A => A) P  ⇒  P");
  const Idx h = x.push_local(p);  // h : P
  check(same(ex, tc.whnf(x.app(x.app(id_fun, p), h)), h), "beta twice: (fun A a => a) P h  ⇒  h");

  // delta: def T : Type := Prop
  const Idx T = x.constant(add_decl("T", DeclKind::Def, {}, type, prop), {});
  check(same(ex, tc.whnf(T), prop), "delta: T  ⇒  Prop");

  // delta with a universe parameter: def Ty.{u} : Sort (u+1) := Sort u
  const NameIdx ty_name = add_decl("Ty", DeclKind::Def, {u_name}, x.sort(lv.succ(u)), x.sort(u));
  check(same(ex, tc.whnf(x.constant(ty_name, {Levels::zero()})), prop), "delta: Ty.{0}  ⇒  Prop");

  // delta, then beta: def K : Prop → Prop := fun A => A
  const Idx K = x.constant(add_decl("K", DeclKind::Def, {}, pi(prop, prop), lam(prop, x.bvar(0))), {});
  check(same(ex, tc.whnf(x.app(K, p)), p), "delta then beta: K P  ⇒  P");

  // opaque keeps its value hidden
  const Idx O = x.constant(add_decl("O", DeclKind::Opaque, {}, type, prop), {});
  check(tc.whnf(O) == O, "opaque does not unfold");

  // A recursor whose major premise is a variable is stuck: iota needs a
  // constructor. (Iota itself is tested on Lean's output, recursor_test.)
  const Idx R = x.constant(add_decl("R", DeclKind::Rec, {}, pi(prop, prop), kNone), {});
  check(same(ex, tc.whnf(x.app(R, p)), x.app(R, p)),
        "a recursor on a variable is stuck");

  // ensure_sort sees through T: with a : T, the Pi (_ : a) → a is a Sort.
  const Idx a = x.push_local(T);
  check(x.kind(tc.infer(pi(a, a))) == ExprKind::Sort, "ensure_sort reduces T to Prop");

  // ensure_pi sees through F: def F : Type := Prop → Prop, and g : F.
  const Idx F = x.constant(add_decl("F", DeclKind::Def, {}, type, pi(prop, prop)), {});
  const Idx g = x.push_local(F);
  check(same(ex, tc.infer(x.app(g, p)), prop), "ensure_pi reduces F to Prop → Prop, so g P : Prop");

  // P : Prop is not a function, even after whnf.
  check(throws<KernelError>([&] { tc.infer(x.app(p, p)); }), "applying a non-function is rejected");

  // infer_only skips the arguments' types; check compares them, even after
  // infer_only has seen the same term: the two keep separate caches.
  const Idx bad_app = x.app(x.app(id_fun, p), p);  // id P P: P is not a proof of P
  check(!throws<KernelError>([&] { tc.infer(bad_app); }), "infer_only takes id P P");
  check(throws<KernelError>([&] { tc.check(Unchecked(bad_app)); }), "check rejects id P P after infer_only took it");

  // --- is_def_eq -------------------------------------------------------------
  const Idx q = x.push_local(prop);  // another Q : Prop
  check(tc.is_def_eq(p, p), "P ≡ P");
  check(!tc.is_def_eq(p, q), "P ≢ Q");
  check(!tc.is_def_eq(prop, type), "Prop ≢ Type");
  check(tc.is_def_eq(x.sort(lv.max(u, u)), x.sort(u)), "Sort (max u u) ≡ Sort u: level equivalence");
  check(tc.is_def_eq(x.app(lam(prop, x.bvar(0)), p), p), "(fun A => A) P ≡ P: beta");
  check(tc.is_def_eq(T, prop) && tc.is_def_eq(prop, T), "T ≡ Prop: delta, on either side");
  check(tc.is_def_eq(x.app(K, p), p), "K P ≡ P: delta, then beta");
  check(tc.is_def_eq(x.app(K, p), x.app(x.constant(x.const_name(K), {}), p)),
        "K P ≡ K P built twice: same head, equal arguments");
  check(!tc.is_def_eq(x.app(K, p), x.app(K, q)), "K P ≢ K Q");
  check(tc.is_def_eq(pi(T, T), pi(prop, prop)), "T → T ≡ Prop → Prop: binder domains and bodies");
  check(tc.is_def_eq(lam(T, x.bvar(0)), lam(prop, x.bvar(0))), "fun (a : T) => a ≡ fun (a : Prop) => a");
  check(!tc.is_def_eq(lam(prop, x.bvar(0)), lam(prop, p)), "fun a => a ≢ fun a => P");

  // An axiom with a universe parameter: equal levels make equal constants.
  const NameIdx ax_name = add_decl("Ax", DeclKind::Axiom, {u_name}, type, kNone);
  const Idx one = lv.succ(Levels::zero());
  check(tc.is_def_eq(x.constant(ax_name, {one}), x.constant(ax_name, {lv.max(one, Levels::zero())})),
        "Ax.{1} ≡ Ax.{max 1 0}");
  check(!tc.is_def_eq(x.constant(ax_name, {one}), x.constant(ax_name, {Levels::zero()})), "Ax.{1} ≢ Ax.{0}");

  // Missing rules decline instead of answering "different".
  check(!tc.is_def_eq(x.app(R, p), p), "R P ≢ P: a stuck recursor is not its major premise");

  // eta
  check(tc.is_def_eq(lam(prop, x.app(g, x.bvar(0))), g) && tc.is_def_eq(g, lam(prop, x.app(g, x.bvar(0)))),
        "fun A => g A ≡ g: eta, on either side");
  check(!tc.is_def_eq(lam(prop, x.app(g, p)), g), "fun A => g P ≢ g");

  // proof irrelevance: h h2 : P, k : Q
  const Idx h2 = x.push_local(p), k = x.push_local(q);
  check(tc.is_def_eq(h, h2), "h ≡ h2: two proofs of P");
  check(!tc.is_def_eq(h, k), "h ≢ k: proofs of different propositions");

  // Structures. U : Type with U.mk : U (no fields), and S : Type with
  // S.mk : Prop → S (one field).
  // `ctor_type` builds the constructor's type from the structure's Const.
  auto add_structure = [&](const char* type_name, const char* ctor_name, auto ctor_type, uint32_t fields,
                           Idx sort) {
    const NameIdx I_name = add_decl(type_name, DeclKind::Induct, {}, sort, kNone);
    const Idx I = x.constant(I_name, {});
    const NameIdx c_name = add_decl(ctor_name, DeclKind::Ctor, {}, ctor_type(I), kNone);
    ex.decl(ex.decl_by_name[I_name]).ctors = {c_name};
    Decl& c = ex.decl(ex.decl_by_name[c_name]);
    c.induct = I_name;
    c.num_fields = fields;
    return std::pair{I, x.constant(c_name, {})};
  };
  const Idx U = add_structure("U", "U.mk", [](Idx I) { return I; }, 0, type).first;
  const Idx u1 = x.push_local(U), u2 = x.push_local(U);
  check(tc.is_def_eq(u1, u2), "u1 ≡ u2 : U, a structure without fields: unit eta");

  const auto [S, S_mk] = add_structure("S", "S.mk", [&](Idx I) { return pi(prop, I); }, 1, type);
  const NameIdx S_name = x.const_name(S);
  const Idx s0 = x.push_local(S);
  check(!tc.is_def_eq(x.app(S_mk, p), x.app(S_mk, q)), "S.mk P ≢ S.mk Q");

  // Projections.
  check(same(ex, tc.infer(x.proj(S_name, 0, s0)), prop), "s.1 : Prop, the type of S's field");
  check(same(ex, tc.whnf(x.proj(S_name, 0, x.app(S_mk, p))), p), "(S.mk P).1  ⇒  P: proj");
  check(tc.is_def_eq(x.proj(S_name, 0, s0), x.proj(S_name, 0, s0)), "s.1 ≡ s.1 built twice");
  check(throws<KernelError>([&] { tc.infer(x.proj(S_name, 1, s0)); }), "s.2 is rejected: S has one field");
  check(throws<KernelError>([&] { tc.infer(x.proj(x.const_name(U), 0, s0)); }),
        "U.1 of s : S is rejected: wrong structure");

  // Structure eta.
  check(tc.is_def_eq(x.app(S_mk, x.proj(S_name, 0, s0)), s0) && tc.is_def_eq(s0, x.app(S_mk, x.proj(S_name, 0, s0))),
        "S.mk s.1 ≡ s: structure eta, on either side");
  check(!tc.is_def_eq(x.app(S_mk, p), s0), "S.mk P ≢ s, since s.1 ≢ P");

  // A proposition-valued structure cannot give out data. PS : Prop with
  // PS.mk : Prop → PS has a field that is a type, not a proof.
  const auto [PS, PS_mk] = add_structure("PS", "PS.mk", [&](Idx I) { return pi(prop, I); }, 1, prop);
  const Idx ps = x.push_local(PS);
  check(throws<KernelError>([&] { tc.infer(x.proj(x.const_name(PS), 0, ps)); }),
        "ps.1 for ps : PS is rejected: a proof cannot give out a type");

  // --- check_decl ------------------------------------------------------------
  // Each call adds one declaration after all the ones above and checks it.
  auto decl_ok = [&](const char* n, DeclKind k, std::vector<NameIdx> ps, Idx t, Idx v) {
    add_decl(n, k, std::move(ps), t, v);
    tc.check_decl(DeclIdx{static_cast<uint32_t>(ex.decls.size() - 1)});
    return true;
  };
  auto decl_rejected = [&](const char* n, DeclKind k, std::vector<NameIdx> ps, Idx t, Idx v) {
    return throws<KernelError>([&] { decl_ok(n, k, std::move(ps), t, v); });
  };
  check(decl_ok("good1", DeclKind::Def, {}, pi(prop, prop), K), "def good1 : Prop → Prop := K");
  check(decl_ok("good2", DeclKind::Def, {}, type, T), "def good2 : Type := T");
  check(decl_rejected("bad1", DeclKind::Def, {}, prop, x.app(K, prop)), "K Prop: the argument Prop is not a Prop");
  check(decl_rejected("bad2", DeclKind::Thm, {}, prop, prop), "a theorem whose type is Prop, not a proposition");
  check(decl_rejected("bad3", DeclKind::Axiom, {}, x.sort(u), kNone), "Sort u without declaring u");
  check(decl_ok("good3", DeclKind::Axiom, {u_name}, x.sort(u), kNone), "Sort u with u declared");
  check(decl_rejected("bad5", DeclKind::Def, {}, prop, lam(p, p)), "fun (a : P) => P has type P → Prop, not Prop");
  check(decl_rejected("bad6", DeclKind::Def, {}, pi(prop, prop), lam(h, h)), "fun (x : h) => …: h is a proof, not a type");

  // --- let -------------------------------------------------------------------
  // let x : Prop := P; x
  const Idx let_x = x.let(prop, p, x.bvar(0));
  check(same(ex, tc.infer(let_x), prop), "(let x : Prop := P; x) : Prop");
  check(same(ex, tc.whnf(let_x), p), "let x : Prop := P; x  ⇒  P: zeta");
  check(tc.is_def_eq(let_x, p), "let x : Prop := P; x ≡ P");
  // let A : Type := Prop; (fun (a : A) => a) P. To apply the function to P,
  // the checker must see that A is Prop: the let variable unfolds to its value.
  const Idx let_A = x.let(type, prop, x.app(lam(x.bvar(0), x.bvar(0)), p));
  check(decl_ok("goodLet", DeclKind::Def, {}, prop, let_A), "def goodLet : Prop := let A : Type := Prop; (fun (a : A) => a) P");
  // The body's type mentions the let variable: let A : Type := Prop; fun (a : A) => a
  // has type A → A with A := Prop put back, so Prop → Prop.
  const Idx let_fn = x.let(type, prop, lam(x.bvar(0), x.bvar(0)));
  check(tc.is_def_eq(tc.infer(let_fn), pi(prop, prop)), "(let A := Prop; fun (a : A) => a) : Prop → Prop");
  check(decl_rejected("badLet", DeclKind::Def, {}, prop, x.let(prop, prop, x.bvar(0))),
        "let x : Prop := Prop: Prop is not a proposition");

  // A declaration may only use the ones before it. Add `early := Later`,
  // then `Later`, then check `early`.
  // add_decl makes one new name per call, so Later's will be the second next.
  const NameIdx later_name{static_cast<uint32_t>(ex.names.size() + 1)};
  add_decl("early", DeclKind::Def, {}, prop, x.constant(later_name, {}));
  const DeclIdx early{static_cast<uint32_t>(ex.decls.size() - 1)};
  check(add_decl("Later", DeclKind::Axiom, {}, prop, kNone) == later_name, "(test setup) Later got the expected name");
  check(throws<KernelError>([&] { tc.check_decl(early); }), "early := Later, with Later declared after it");

  if (failures) return EXIT_FAILURE;
  std::printf("typecheck_test: all passed\n");
  return EXIT_SUCCESS;
}
