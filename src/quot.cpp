// Quotient types: the official kernel's quot.cpp and quot.h.
//
// --- 1. The problem -----------------------------------------------------------
//
// Take a type and a rule for when two of its elements count as the same, and
// make a new type in which they are the same. Parity: the naturals, with
// "same remainder mod 2" as the rule, give a type with two values, even and
// odd. Fractions (1/2 = 2/4) and unordered pairs ({a, b} = {b, a}) are the
// same kind of thing.
//
//   def sameParity (a b : Nat) : Prop := a % 2 = b % 2
//   def Parity := Quot sameParity
//
// --- 2. The four constants ----------------------------------------------------
//
//   Quot      {α : Sort u} (r : α → α → Prop) : Sort u
//             the type: α with the elements r relates glued together
//   Quot.mk   {α : Sort u} (r : α → α → Prop) (a : α) : Quot r
//             the class of a: Quot.mk sameParity 3 is "odd"
//   Quot.lift {α : Sort u} {r : α → α → Prop} {β : Sort v} (f : α → β)
//             : (∀ a b, r a b → f a = f b) → Quot r → β
//             the only way out: f, if f gives related elements the same
//             result; isOdd is (fun a => a % 2 == 1) lifted
//   Quot.ind  {α : Sort u} {r : α → α → Prop} {β : Quot r → Prop}
//             : (∀ a, β (Quot.mk r a)) → ∀ q : Quot r, β q
//             proofs: every element of Quot r is some Quot.mk r a
//
// and an ordinary axiom of Lean's library, not of the kernel:
//
//   Quot.sound : r a b → Quot.mk r a = Quot.mk r b      mk 1 = mk 3
//
// Why lift needs its proof: with mk 1 = mk 3, a function that takes the 1 or
// the 3 back out would prove 1 = 3. A function that cannot tell related
// elements apart is safe. ind needs no such proof: its results are proofs,
// and any two proofs of one proposition are equal anyway.
//
// --- 3. What the kernel does --------------------------------------------------
//
// An inductive type cannot say "mk 1 and mk 3 are the same value", so Quot
// is built into the kernel: the four types are written out in its code. The
// export declares them, and the kernel must not trust what it says (a lift
// without its proof gives 1 = 3), so check_quot builds each type and
// compares. Their types use Eq, which must be there first, with its usual
// shape (check_eq_type), and Quot and Quot.mk, which must be the built-in
// ones: arena's forged-quot-ind declares a Quot.ind over a `def Quot` of its
// own, whose delta unfolding glues nothing.
//
// Lift and ind compute when they meet mk, as recursors do when they meet a
// constructor (quot_reduce_rec, called by whnf):
//
//   Quot.lift f h (Quot.mk r a)  ⇒  f a
//   Quot.ind  h   (Quot.mk r a)  ⇒  h a
//
// Without the first rule lift would be as good as an axiom: isOdd (mk 3)
// would not compute to true.
#include "typecheck.hpp"

namespace cxxlean {

namespace {
constexpr Idx kAnon = 0;  // the anonymous name, for the FVars we make
}  // namespace

// The declaration named `name` among the first `n` of the file, or nullptr.
const Decl* TypeChecker::find_visible(const std::string& name, uint32_t n) const {
  for (uint32_t i = 0; i < n; ++i)
    if (ex_.name_to_string(ex_.decls[i].name) == name) return &ex_.decls[i];
  return nullptr;
}

// Eq is the inductive type Lean declares, `Eq.{u} {α : Sort u} : α → α → Prop`
// with the one constructor `Eq.refl.{u} {α : Sort u} (a : α) : Eq a a`. The
// official check_eq_type. Eq comes before Quot in the file.
void TypeChecker::check_eq_type(uint32_t i) {
  const Decl* eq = find_visible("Eq", i);
  if (!eq || eq->kind != DeclKind::Induct) throw KernelError("Quot needs the inductive type Eq declared before it");
  if (eq->lparams.size() != 1 || eq->ctors.size() != 1)
    throw KernelError("Quot needs Eq with one universe parameter and one constructor");
  const Idx prop = x_.sort(Levels::zero());
  {
    const Idx alpha = x_.push_local(kAnon, x_.sort(lv_.param(eq->lparams[0])));
    const Idx want = x_.mk_pi({alpha}, x_.arrow(alpha, x_.arrow(alpha, prop)));
    if (!x_.is_equal(eq->type, want, lv_)) throw KernelError("Quot needs Eq : {α : Sort u} → α → α → Prop");
  }
  const Decl* refl = find_decl(eq->ctors[0]);
  if (!refl || refl->lparams.size() != 1) throw KernelError("Quot needs Eq.refl with one universe parameter");
  const Idx u = lv_.param(refl->lparams[0]);
  const Idx alpha = x_.push_local(kAnon, x_.sort(u));
  const Idx a = x_.push_local(kAnon, alpha);
  const Idx want = x_.mk_pi({alpha, a}, x_.mk_app(x_.constant(eq->name, {u}), {alpha, a, a}));
  if (!x_.is_equal(refl->type, want, lv_)) throw KernelError("Quot needs Eq.refl : {α : Sort u} → (a : α) → a = a");
}

// Declaration i is one of the four constants of section 2: build its type,
// as the official environment::add_quot does, and compare.
void TypeChecker::check_quot(uint32_t i) {
  const Decl& d = ex_.decls[i];
  const std::string name = ex_.name_to_string(d.name);
  static const char* const kNames[] = {"Quot", "Quot.mk", "Quot.lift", "Quot.ind"};
  const std::string want_name = kNames[static_cast<int>(d.quot)];
  if (name != want_name) throw KernelError(name + ": this quot declaration must be named " + want_name);
  const size_t nlevels = d.quot == QuotKind::Lift ? 2 : 1;
  if (d.lparams.size() != nlevels)
    throw KernelError(name + ": it must have " + std::to_string(nlevels) + " universe parameter(s)");
  check_eq_type(i);

  // The names the types use: Quot, and Quot.mk for ind. They must be the
  // built-in ones, declared before: a `def Quot := …` of one's own, opened
  // up by delta, would glue nothing, and Quot.sound would prove anything.
  Idx quot_name = d.name;
  if (d.quot != QuotKind::Type) {
    const Decl* q = find_visible("Quot", i);
    if (!q || q->kind != DeclKind::Quot || q->quot != QuotKind::Type)
      throw KernelError(name + " needs the built-in Quot declared before it");
    quot_name = q->name;
  }
  const Idx u = lv_.param(d.lparams[0]);
  const Idx sort_u = x_.sort(u), prop = x_.sort(Levels::zero());

  // {α : Sort u} (r : α → α → Prop), and `Quot r`.
  const Idx alpha = x_.push_local(kAnon, sort_u);
  const Idx r = x_.push_local(kAnon, x_.arrow(alpha, x_.arrow(alpha, prop)));
  const Idx quot_r = x_.mk_app(x_.constant(quot_name, {u}), {alpha, r});

  Idx want = kNone;
  switch (d.quot) {
    case QuotKind::Type:  // Quot : {α : Sort u} → (α → α → Prop) → Sort u
      want = x_.mk_pi({alpha, r}, sort_u);
      break;
    case QuotKind::Ctor: {  // Quot.mk : … → (a : α) → Quot r
      const Idx a = x_.push_local(kAnon, alpha);
      want = x_.mk_pi({alpha, r, a}, quot_r);
      break;
    }
    case QuotKind::Lift: {  // Quot.lift : … {β : Sort v} (f : α → β) → (∀ a b, r a b → f a = f b) → Quot r → β
      const Idx v = lv_.param(d.lparams[1]);
      const Idx beta = x_.push_local(kAnon, x_.sort(v));
      const Idx f = x_.push_local(kAnon, x_.arrow(alpha, beta));
      const Idx a = x_.push_local(kAnon, alpha), b = x_.push_local(kAnon, alpha);
      const Idx eq = x_.constant(find_visible("Eq", i)->name, {v});
      const Idx f_a_eq_f_b = x_.mk_app(eq, {beta, x_.app(f, a), x_.app(f, b)});
      const Idx sanity = x_.mk_pi({a, b}, x_.arrow(x_.mk_app(r, {a, b}), f_a_eq_f_b));
      want = x_.mk_pi({alpha, r, beta, f}, x_.arrow(sanity, x_.arrow(quot_r, beta)));
      break;
    }
    case QuotKind::Ind: {  // Quot.ind : … {β : Quot r → Prop} → (∀ a, β (Quot.mk r a)) → ∀ q, β q
      const Decl* mk = find_visible("Quot.mk", i);
      if (!mk || mk->kind != DeclKind::Quot || mk->quot != QuotKind::Ctor)
        throw KernelError("Quot.ind needs the built-in Quot.mk declared before it");
      const Idx beta = x_.push_local(kAnon, x_.arrow(quot_r, prop));
      const Idx a = x_.push_local(kAnon, alpha);
      const Idx mk_a = x_.mk_app(x_.constant(mk->name, {u}), {alpha, r, a});
      const Idx q = x_.push_local(kAnon, quot_r);
      want = x_.mk_pi({alpha, r, beta}, x_.arrow(x_.mk_pi({a}, x_.app(beta, mk_a)), x_.mk_pi({q}, x_.app(beta, q))));
      break;
    }
  }
  if (!x_.is_equal(d.type, want, lv_)) throw KernelError(name + ": its type differs from the kernel's own");
}

// Section 3's rules, the official quot_reduce_rec. In
//
//   Quot.lift {α} {r} {β} f h q …      Quot.ind {α} {r} {β} h q …
//                         3   5                           3 4
//
// put q in whnf; if it is `Quot.mk r a`, the result is the argument at
// position 3 applied to a, then to the arguments after q. kNone otherwise.
Idx TypeChecker::quot_reduce_rec(Idx e) {
  const Idx fn = x_.get_app_fn(e);
  if (x_.kind(fn) != ExprKind::Const) return kNone;
  const Decl* d = find_decl(x_.const_name(fn));
  if (!d || d->kind != DeclKind::Quot) return kNone;
  size_t mk_pos;
  if (d->quot == QuotKind::Lift) mk_pos = 5;
  else if (d->quot == QuotKind::Ind) mk_pos = 4;
  else return kNone;
  const size_t arg_pos = 3;
  const std::vector<Idx> args = x_.get_app_args(e);
  if (args.size() <= mk_pos) return kNone;

  const Idx mk = whnf(args[mk_pos]);
  const Idx mk_fn = x_.get_app_fn(mk);
  if (x_.kind(mk_fn) != ExprKind::Const) return kNone;  // stuck: a variable, …
  const Decl* m = find_decl(x_.const_name(mk_fn));
  if (!m || m->kind != DeclKind::Quot || m->quot != QuotKind::Ctor || x_.get_app_args(mk).size() != 3) return kNone;

  Idx r = x_.app(args[arg_pos], x_.app_arg(mk));  // f a, or h a
  for (size_t i = mk_pos + 1; i < args.size(); ++i) r = x_.app(r, args[i]);
  return r;
}

}  // namespace cxxlean
