// Unit tests for instantiate / abstract, and for compact.
#include <signal.h>
#include <sys/wait.h>
#include <unistd.h>

#include <cstdio>
#include <cstdlib>

#include "../src/expr.hpp"

using namespace cxxlean;

namespace {

int failures = 0;

void check(bool ok, const char* what) {
  if (!ok) {
    std::printf("FAIL: %s\n", what);
    ++failures;
  }
}

// Whether f() stops the program, run in a child process.
template <class F>
bool aborts(F f) {
  std::fflush(stdout);
  const pid_t pid = fork();
  if (pid == 0) {
    std::freopen("/dev/null", "w", stderr);  // the message is expected
    f();
    std::_Exit(0);
  }
  int status = 0;
  waitpid(pid, &status, 0);
  return WIFSIGNALED(status) && WTERMSIG(status) == SIGABRT;
}

// Structural equality, for the tests only.
bool same(const Exprs& x, Idx a, Idx b) {
  if (a == b) return true;
  const ExprNode &m = x[a], &n = x[b];
  if (m.kind != n.kind) return false;
  switch (m.kind) {
    case ExprKind::BVar:
    case ExprKind::FVar:
    case ExprKind::Sort: return m.a == n.a;
    case ExprKind::App: return same(x, m.a, n.a) && same(x, m.b, n.b);
    case ExprKind::Lam:
    case ExprKind::Pi: return same(x, m.b, n.b) && same(x, m.c, n.c);
    default: return false;
  }
}

}  // namespace

int main() {
  Export ex;
  ex.names.push_back(NameNode{});
  ex.levels.push_back(LevelNode{});
  Exprs x(ex);
  const Idx prop = x.sort(0);
  const Idx anon = 0;

  // fun y : Prop => bvar 1   (bvar 1 is a variable bound outside)
  const Idx body = x.binder(ExprKind::Lam, anon, prop, x.bvar(1), BinderInfo::Default);
  check(x.loose_bvar_range(body) == 1, "range of fun y => bvar 1 is 1");
  check(x.loose_bvar_range(x.binder(ExprKind::Lam, anon, prop, x.bvar(0), BinderInfo::Default)) == 0,
        "fun y => y is closed");

  const Idx a = x.push_local(anon, prop);
  const Idx opened = x.instantiate(body, a);
  check(same(x, opened, x.binder(ExprKind::Lam, anon, prop, a, BinderInfo::Default)),
        "instantiate replaces the outer bvar with the fvar");
  check(x.loose_bvar_range(opened) == 0 && x.has_fvar(opened), "opened term is closed and has the fvar");
  check(same(x, x.abstract(opened, a), body), "abstract undoes instantiate");

  check(same(x, x.instantiate(x.bvar(0), a), a), "bvar 0 becomes the value");
  check(same(x, x.instantiate(x.bvar(2), a), x.bvar(1)), "bvar 2 is lowered to bvar 1");

  // Several at once: in `fun x y => x y (bvar 2)`, the body is
  // `bvar 1 bvar 0 (bvar 2)`; putting in [a, c] for x, y gives `a c (bvar 0)`.
  {
    const Idx c = x.push_local(anon, prop);
    const Idx s[2] = {a, c};
    const Idx b = x.app(x.app(x.bvar(1), x.bvar(0)), x.bvar(2));
    check(same(x, x.instantiate_rev(b, 2, s), x.app(x.app(a, c), x.bvar(0))), "instantiate with two values");
    check(same(x, x.instantiate(x.instantiate(b, c), a), x.instantiate_rev(b, 2, s)), "two at once is one after the other");
    // abstract over [a, c]: a, the outer one, becomes bvar 1.
    const Idx ac = x.app(a, c);
    check(same(x, x.abstract(ac, 2, s), x.app(x.bvar(1), x.bvar(0))), "abstract with two variables");
    check(same(x, x.instantiate_rev(x.abstract(ac, 2, s), 2, s), ac), "instantiate_rev undoes abstract");
  }

  // A loose bvar range too big for a node's 15 bits goes to a side table.
  {
    const Exprs::Mark m = x.mark();
    const Idx far = x.bvar(40000);
    const Idx lam = x.binder(ExprKind::Lam, anon, prop, far, BinderInfo::Default);
    check(x.loose_bvar_range(far) == 40001 && x.loose_bvar_range(lam) == 40000, "wide ranges are exact");
    check(x.loose_bvar_range(x.binder(ExprKind::Lam, anon, prop, x.bvar(32766), BinderInfo::Default)) == 32766,
          "the largest range a node holds itself");
    x.truncate(m);
    check(ex.wide_ranges.empty(), "truncate drops the wide ranges of dropped nodes");
    if (kPoison) check(aborts([&] { (void)x.kind(far); }), "poisoned: a truncated node reads as dead");
  }

  // Sharing: a term of size 2^40 as a tree, 41 nodes as a DAG.
  Idx big = a;
  for (int i = 0; i < 40; ++i) big = x.app(big, big);
  size_t before = ex.exprs.size();
  Idx lam = x.abstract(big, a);
  check(x.loose_bvar_range(lam) == 1, "abstracted DAG has bvar 0 loose");
  x.instantiate(lam, a);
  check(ex.exprs.size() - before < 100, "a shared term is rewritten once per distinct node");

  // compact: of the nodes made after a mark, keep the ones the roots reach,
  // moved down to the mark (poisoned: moved to the end, the old ones dead).
  {
    const Exprs::Mark m = x.mark();
    const Idx garbage = x.app(a, prop);
    Idx keep = x.app(x.app(prop, a), prop);  // Prop a Prop: the shape is all that matters here
    const Idx old_keep = keep;
    const size_t to = kPoison ? ex.exprs.size() : m.exprs;
    Exprs::Relocation moved;
    check(x.compact(m, {&keep}, moved), "compact succeeds");
    check(ex.exprs.size() == to + 2, "only `Prop a` and `Prop a Prop` are left");
    check(moved(garbage) == kNone && moved(a) == a, "garbage is gone, older nodes stay");
    check(keep == to + 1 && same(x, keep, x.app(x.app(prop, a), prop)), "the root moved down");
    if (kPoison) {
      check(aborts([&] { (void)x.kind(garbage); }), "poisoned: reading a dropped node stops");
      check(aborts([&] { (void)x.kind(old_keep); }), "poisoned: so does the old place of a kept one");
      check(!aborts([&] { (void)x.kind(keep); }), "poisoned: the kept node reads fine");
    }
    const size_t n = ex.exprs.size();
    check(x.app(x.app(prop, a), prop) == keep && ex.exprs.size() == n, "hash-consing finds the moved nodes");
    x.app(a, prop);
    check(ex.exprs.size() == n + 1, "a dropped node is made afresh");
  }
  {
    // A variable made after the mark: its local context entry would have to
    // stay, so compact refuses.
    const Exprs::Mark m = x.mark();
    Idx t = x.app(x.push_local(anon, prop), a);
    Exprs::Relocation moved;
    const size_t n = ex.exprs.size();
    check(!x.compact(m, {&t}, moved) && ex.exprs.size() == n, "compact keeps a new variable's terms");
  }

  if (failures) return EXIT_FAILURE;
  std::printf("expr_test: all passed\n");
  return EXIT_SUCCESS;
}
