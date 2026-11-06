// Unit tests for infer (infer_only mode).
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
    case ExprKind::Pi: return same(ex, m.b, n.b) && same(ex, m.c, n.c);
    default: return false;
  }
}

template <class F>
bool throws_kernel_error(F f) {
  try {
    f();
  } catch (const KernelError&) {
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
  const Idx anon = 0;
  const Idx prop = x.sort(Levels::zero());
  const Idx type = x.sort(lv.succ(Levels::zero()));
  auto lam = [&](Idx t, Idx b) { return x.binder(ExprKind::Lam, anon, t, b, BinderInfo::Default); };
  auto pi = [&](Idx t, Idx b) { return x.binder(ExprKind::Pi, anon, t, b, BinderInfo::Default); };

  // Sort
  check(same(ex, tc.infer(prop), type), "Prop : Type");

  // Lam: fun (A : Prop) (a : A) => a  :  (A : Prop) → A → A
  // Inside the inner binder, A is bvar 1 and a is bvar 0.
  const Idx id_fun = lam(prop, lam(x.bvar(0), x.bvar(0)));
  check(same(ex, tc.infer(id_fun), pi(prop, pi(x.bvar(0), x.bvar(1)))), "type of the identity function");

  // App: (fun (A : Prop) (a : A) => a) P  :  P → P
  const Idx p = x.push_local(anon, prop);
  check(same(ex, tc.infer(x.app(id_fun, p)), pi(p, p)), "applying it to P gives P → P");

  // Pi: (A : Prop) → A  :  Sort (imax 1 0)
  const Idx t = tc.infer(pi(prop, x.bvar(0)));
  check(x.kind(t) == ExprKind::Sort, "a Pi type is a Sort");
  const LevelNode l = ex.levels[x[t].a];
  check(l.kind == LevelKind::IMax && same_level(ex, l.a, lv.succ(Levels::zero())) && l.b == Levels::zero(),
        "its level is imax 1 0, built but not simplified");

  // Const: a declaration `Id.{u} : Sort u → Sort u`, used as `Id.{0}`.
  ex.strings.push_back("Id");
  ex.names.push_back(NameNode{NameKind::Str, 0, 0});
  const Idx id_name = 1;
  ex.strings.push_back("u");
  ex.names.push_back(NameNode{NameKind::Str, 0, 1});
  const Idx u_name = 2;
  ex.levels.push_back(LevelNode{LevelKind::Param, u_name});
  const Idx u = static_cast<Idx>(ex.levels.size() - 1);
  Decl d;
  d.name = id_name;
  d.lparams = {u_name};
  d.type = pi(x.sort(u), x.sort(u));
  ex.decls.push_back(d);
  ex.decl_by_name[id_name] = 0;
  check(same(ex, tc.infer(x.constant(id_name, {Levels::zero()})), pi(prop, prop)),
        "Id.{0} : Prop → Prop");
  check(throws_kernel_error([&] { tc.infer(x.constant(id_name, {})); }), "Id with no levels is rejected");
  check(throws_kernel_error([&] { tc.infer(x.constant(u_name, {})); }), "an unknown constant is rejected");

  check(throws_kernel_error([&] { tc.infer(x.bvar(0)); }), "a loose bvar is rejected");

  if (failures) return EXIT_FAILURE;
  std::printf("typecheck_test: all passed\n");
  return EXIT_SUCCESS;
}
