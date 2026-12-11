// Literals: Nat and String values written out compactly, as the official
// kernel handles them (infer_lit, nat_lit_to_constructor,
// string_lit_to_constructor, is_def_eq_offset, try_string_lit_expansion).
//
// --- What a literal is ----------------------------------------------------------
//
//   inductive Nat | zero : Nat | succ : Nat → Nat
//
// 5 is succ (succ (succ (succ (succ zero)))). Written that way 2^64 would
// not fit in memory, so a Lean term may hold a NatLit node instead, with the
// decimal digits: {"natVal":"5"}. It means the same as the constructors and
// is just stored compactly. Likewise a StrLit, "abc", means
//
//   String.ofList [Char.ofNat 97, Char.ofNat 98, Char.ofNat 99]
//
// --- What the kernel does with them -----------------------------------------------
//
// Every rule that looks for constructors opens a literal one layer when it
// needs to, and no further:
//
//   infer    5 : Nat, "abc" : String
//   iota     Nat.rec … 5 sees succ 4 (4 still a literal); a string, its
//            String.ofList form
//   proj     a projection out of "abc" sees its String.ofList form
//   def eq   5 ≡ succ x when 4 ≡ x (is_def_eq_offset); 0 ≡ Nat.zero; two
//            literals by their digits; "abc" ≡ String.ofList … by expanding
//   whnf     Nat.succ 4 is 5
//
// A literal only means this if Nat is the inductive type above, and a
// string only if String.ofList, Char.ofNat and List have the types the
// expansion needs. The kernel checks these shapes before it uses a literal
// (check_nat_type, check_string_type), as it checks Eq for Quot. A file whose
// Nat differs declines: its literals are not what the kernel knows.
#include <gmpxx.h>

#include "typecheck.hpp"

namespace cxxlean {

namespace {

// Fingerprints of Lean's own Nat functions, one line per function and Lean
// version: {name, version, SHA-256}. Made by tools/nat_fingerprints.sh.
struct NatFingerprint {
  const char* op;
  const char* version;
  const char* hex;
};
constexpr NatFingerprint kNatFingerprints[] = {
#include "nat_fingerprints.inc"
};

// Numbers above this many bytes are not worth computing: decline. (The
// official kernel has the same bound, LEAN_NAT_MAX_SIZE, but rejects.)
constexpr size_t kMaxNatBytes = size_t{128} << 20;
void check_size(size_t bits) {
  if (bits / 8 > kMaxNatBytes) throw NotImplemented("literals: a number too big to compute");
}
}  // namespace

// The constants literals are made of, found by name once (or None).
const TypeChecker::LitConsts& TypeChecker::lit_consts() {
  if (!lit_.found) {
    lit_.found = true;
    for (const Decl& d : ex_.decls) {
      const std::string n = ex_.name_to_string(d.name);
      if (n == "Nat") lit_.nat = d.name;
      else if (n == "Nat.zero") lit_.zero = d.name;
      else if (n == "Nat.succ") lit_.succ = d.name;
      else if (n == "String") lit_.string = d.name;
      else if (n == "String.ofList") lit_.of_list = d.name;
      else if (n == "Char") lit_.chr = d.name;
      else if (n == "Char.ofNat") lit_.of_nat = d.name;
      else if (n == "List") lit_.list = d.name;
      else if (n == "List.nil") lit_.nil = d.name;
      else if (n == "List.cons") lit_.cons = d.name;
      else if (n == "Bool.true") lit_.bool_true = d.name;
      else if (n == "Bool.false") lit_.bool_false = d.name;
      else if (n == "eagerReduce") lit_.eager_reduce = d.name;
      for (GmpOp op : kGmpOps)
        if (n == gmp_name(op)) lit_.ops[std::to_underlying(op)] = d.name;
    }
    for (NameIdx& op : lit_.ops)
      if (op == NameIdx::Anonymous) op = NameIdx::None;
  }
  return lit_;
}

// The declaration named `name`, if the current declaration may use it.
const Decl* TypeChecker::visible_decl(NameIdx name) const {
  if (name == NameIdx::None) return nullptr;
  auto it = ex_.decl_by_name.find(name);
  return it == ex_.decl_by_name.end() || std::to_underlying(it->second) >= visible_ ? nullptr : &ex_.decl(it->second);
}

// Nat is `inductive Nat : Type | zero : Nat | succ : Nat → Nat`.
void TypeChecker::check_nat_type() {
  const LitConsts& c = lit_consts();
  const Decl* nat = visible_decl(c.nat);
  if (!nat) throw KernelError("a Nat literal needs Nat declared before it");
  if (lit_.nat_ok == Known::NotYet) {
    const Idx Nat = x_.constant(c.nat, {});
    const Decl* zero = find_decl(c.zero);
    const Decl* succ = find_decl(c.succ);
    const bool ok = nat->kind == DeclKind::Induct && nat->lparams.empty() && nat->num_params == 0 &&
                    nat->num_indices == 0 && nat->ctors.size() == 2 && nat->ctors[0] == c.zero &&
                    nat->ctors[1] == c.succ && x_.is_equal(nat->type.as_written(), x_.sort(lv_.succ(Levels::zero())), lv_) &&
                    zero && x_.is_equal(zero->type.as_written(), Nat, lv_) && succ &&
                    x_.is_equal(succ->type.as_written(), x_.arrow(Nat, Nat), lv_);
    lit_.nat_ok = ok ? Known::Yes : Known::No;
  }
  if (lit_.nat_ok == Known::No) throw NotImplemented("literals: Nat is not the usual inductive type");
}

// String.ofList : List Char → String, Char.ofNat : Nat → Char, and List with
// its nil and cons, all declared before the current declaration.
void TypeChecker::check_string_type() {
  check_nat_type();
  const LitConsts& c = lit_consts();
  for (NameIdx n : {c.string, c.of_list, c.chr, c.of_nat, c.list, c.nil, c.cons})
    if (!visible_decl(n)) throw KernelError("a String literal needs String, Char and List declared before it");
  if (lit_.string_ok == Known::NotYet) {
    const Idx type = x_.sort(lv_.succ(Levels::zero()));
    const Idx Nat = x_.constant(c.nat, {}), String = x_.constant(c.string, {}), Char = x_.constant(c.chr, {});
    const Idx list_char = x_.app(x_.constant(c.list, {Levels::zero()}), Char);
    // List.{u} : Type u → Type u, nil : {α : Type u} → List α,
    // cons : {α : Type u} → α → List α → List α
    const Decl* list = find_decl(c.list);
    bool ok = list->kind == DeclKind::Induct && list->lparams.size() == 1 && list->ctors.size() == 2 &&
              list->ctors[0] == c.nil && list->ctors[1] == c.cons;
    if (ok) {
      const Idx u = lv_.param(list->lparams[0]);
      const Idx type_u = x_.sort(lv_.succ(u));
      const Idx alpha = x_.push_local(type_u);
      const Idx list_a = x_.app(x_.constant(c.list, {u}), alpha);
      const Decl* nil = find_decl(c.nil);
      const Decl* cons = find_decl(c.cons);
      ok = x_.is_equal(list->type.as_written(), x_.arrow(type_u, type_u), lv_) && nil->lparams == list->lparams &&
           cons->lparams == list->lparams && x_.is_equal(nil->type.as_written(), x_.mk_pi({alpha}, list_a), lv_) &&
           x_.is_equal(cons->type.as_written(), x_.mk_pi({alpha}, x_.arrow(alpha, x_.arrow(list_a, list_a))), lv_);
    }
    ok = ok && x_.is_equal(find_decl(c.string)->type.as_written(), type, lv_) && x_.is_equal(find_decl(c.chr)->type.as_written(), type, lv_) &&
         x_.is_equal(find_decl(c.of_list)->type.as_written(), x_.arrow(list_char, String), lv_) &&
         x_.is_equal(find_decl(c.of_nat)->type.as_written(), x_.arrow(Nat, Char), lv_);
    lit_.string_ok = ok ? Known::Yes : Known::No;
  }
  if (lit_.string_ok == Known::No) throw NotImplemented("literals: String, Char or List are not the usual ones");
}

Idx TypeChecker::infer_lit(Idx e) {
  if (x_.kind(e) == ExprKind::NatLit) {
    check_nat_type();
    return x_.constant(lit_consts().nat, {});
  }
  check_string_type();
  return x_.constant(lit_consts().string, {});
}

void TypeChecker::count_lit_step() {
  if (++lit_steps_ > kLitSteps) throw NotImplemented("literals: arithmetic on large numbers, one step at a time");
}

// 0 is Nat.zero; n + 1 is Nat.succ n, with n a literal again.
Idx TypeChecker::nat_lit_to_constructor(Idx e) {
  check_nat_type();
  count_lit_step();
  const mpz_class& v = x_.nat_value(e);
  if (v == 0) return x_.constant(lit_.zero, {});
  const mpz_class pred = v - 1;  // before nat_lit grows the table, moving v
  return x_.app(x_.constant(lit_.succ, {}), x_.nat_lit(pred));
}

// "abc" is String.ofList [Char.ofNat 97, Char.ofNat 98, Char.ofNat 99], the
// characters read as UTF-8 code points.
Idx TypeChecker::string_lit_to_constructor(Idx e) {
  check_string_type();
  const std::string& s = x_.str_value(e);
  std::vector<uint32_t> cps;
  for (size_t i = 0; i < s.size();) {
    const unsigned char b = s[i];
    const int len = b < 0x80 ? 1 : b < 0xE0 ? 2 : b < 0xF0 ? 3 : 4;
    uint32_t cp = len == 1 ? b : b & (0xFF >> (len + 1));
    for (int k = 1; k < len && i + k < s.size(); ++k) cp = (cp << 6) | (static_cast<unsigned char>(s[i + k]) & 0x3F);
    cps.push_back(cp);
    i += len;
  }
  const Idx Char = x_.constant(lit_.chr, {});
  Idx r = x_.app(x_.constant(lit_.nil, {Levels::zero()}), Char);
  const Idx cons = x_.app(x_.constant(lit_.cons, {Levels::zero()}), Char);
  const Idx of_nat = x_.constant(lit_.of_nat, {});
  for (size_t i = cps.size(); i-- > 0;)
    r = x_.mk_app(cons, {x_.app(of_nat, x_.nat_lit(mpz_class(cps[i]))), r});
  return x_.app(x_.constant(lit_.of_list, {}), r);
}

// 0, or Nat.zero.
bool TypeChecker::is_nat_zero(Idx t) {
  if (x_.kind(t) == ExprKind::NatLit) return x_.nat_value(t) == 0;
  return x_.kind(t) == ExprKind::Const && x_.const_name(t) == lit_consts().zero;
}

// For n + 1 written as a literal or as Nat.succ n: n. kNone otherwise.
Idx TypeChecker::is_nat_succ(Idx t) {
  if (x_.kind(t) == ExprKind::NatLit) {
    if (x_.nat_value(t) == 0) return kNone;
    count_lit_step();
    const mpz_class pred = x_.nat_value(t) - 1;  // before nat_lit grows the table
    return x_.nat_lit(pred);
  }
  if (x_.kind(t) == ExprKind::App && x_.kind(x_.app_fn(t)) == ExprKind::Const &&
      x_.const_name(x_.app_fn(t)) == lit_consts().succ)
    return x_.app_arg(t);
  return kNone;
}

// 0 ≡ 0, and n + 1 ≡ m + 1 when n ≡ m, whichever way each side is written.
TypeChecker::LBool TypeChecker::is_def_eq_offset(Idx t, Idx s) {
  if (is_nat_zero(t) && is_nat_zero(s)) return LBool::True;
  const Idx pt = is_nat_succ(t), ps = is_nat_succ(s);
  if (pt != kNone && ps != kNone) return is_def_eq_core(pt, ps) ? LBool::True : LBool::False;
  return LBool::Undef;
}

// "abc" ≡ String.ofList …: expand the literal and compare.
TypeChecker::LBool TypeChecker::try_string_lit_expansion(Idx t, Idx s) {
  for (int k = 0; k < 2; ++k, std::swap(t, s)) {
    if (x_.kind(t) == ExprKind::StrLit && x_.kind(s) == ExprKind::App && x_.kind(x_.app_fn(s)) == ExprKind::Const &&
        x_.const_name(x_.app_fn(s)) == lit_consts().of_list)
      return is_def_eq_core(whnf(string_lit_to_constructor(t)), s) ? LBool::True : LBool::False;
  }
  return LBool::Undef;
}

// Whether GMP may compute op: the declaration of its name must be visible
// and its fingerprint one of Lean's own (fingerprint.cpp). Otherwise the
// function is unfolded like any other.
bool TypeChecker::gmp_trusted(GmpOp op) {
  const size_t k = std::to_underlying(op);
  const Decl* d = visible_decl(lit_consts().ops[k]);
  if (!d) return false;
  if (lit_.trusted[k] == Known::NotYet) {
    const std::string hex = to_hex(decl_fingerprint(ex_.index_of(*d)));
    lit_.trusted[k] = Known::No;
    for (const NatFingerprint& f : kNatFingerprints)
      if (gmp_name(op) == std::string(f.op) && hex == f.hex) lit_.trusted[k] = Known::Yes;
  }
  return lit_.trusted[k] == Known::Yes;
}

// The official reduce_nat: Nat.succ n, and the functions of GmpOp on two
// arguments, when the arguments compute to literals. The result is a
// literal (or Bool.true / Bool.false for beq and ble). kNone otherwise.
Idx TypeChecker::reduce_nat(Idx e) {
  if (x_.kind(e) != ExprKind::App) return kNone;
  const Idx f = x_.app_fn(e);
  const LitConsts& c = lit_consts();
  // A literal, or Nat.zero: its value.
  auto value = [&](Idx t, mpz_class& v) {
    if (x_.kind(t) == ExprKind::NatLit) {
      v = x_.nat_value(t);
      return true;
    }
    v = 0;
    return is_nat_zero(t);
  };

  if (x_.kind(f) == ExprKind::Const && x_.const_name(f) == c.succ && c.succ != NameIdx::None) {
    mpz_class v;
    if (!value(whnf(x_.app_arg(e)), v)) return kNone;
    check_nat_type();
    return x_.nat_lit(v + 1);
  }

  if (x_.kind(f) != ExprKind::App) return kNone;
  const Idx g = x_.app_fn(f);
  if (x_.kind(g) != ExprKind::Const) return kNone;
  GmpOp op = GmpOp::Count;  // none yet
  for (GmpOp o : kGmpOps)
    if (c.ops[std::to_underlying(o)] == x_.const_name(g)) op = o;
  if (op == GmpOp::Count || !gmp_trusted(op)) return kNone;
  mpz_class a, b;
  if (!value(whnf(x_.app_arg(f)), a)) return kNone;
  if (!value(whnf(x_.app_arg(e)), b)) return kNone;
  check_nat_type();

  const size_t abits = mpz_sizeinbase(a.get_mpz_t(), 2), bbits = mpz_sizeinbase(b.get_mpz_t(), 2);
  mpz_class r;
  switch (op) {
    case GmpOp::Add: check_size(std::max(abits, bbits) + 1); r = a + b; break;
    case GmpOp::Sub: r = a >= b ? mpz_class(a - b) : mpz_class(0); break;  // cut off at 0
    case GmpOp::Mul: check_size(abits + bbits); r = a * b; break;
    case GmpOp::Div: r = b == 0 ? mpz_class(0) : mpz_class(a / b); break;  // x / 0 = 0
    case GmpOp::Mod: r = b == 0 ? a : mpz_class(a % b); break;  // x % 0 = x
    case GmpOp::Gcd: mpz_gcd(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); break;
    case GmpOp::Beq:  // these two give a Bool
    case GmpOp::Ble:
      if (c.bool_true == NameIdx::None || c.bool_false == NameIdx::None) return kNone;
      return x_.constant((op == GmpOp::Beq ? a == b : a <= b) ? c.bool_true : c.bool_false, {});
    case GmpOp::Land: mpz_and(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); break;
    case GmpOp::Lor: mpz_ior(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); break;
    case GmpOp::Xor: mpz_xor(r.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t()); break;
    case GmpOp::ShiftLeft:  // a * 2^b
      if (a == 0) break;    // 0 * 2^b = 0, however big b is
      if (!b.fits_ulong_p()) throw NotImplemented("literals: a number too big to compute");
      check_size(abits + b.get_ui());
      mpz_mul_2exp(r.get_mpz_t(), a.get_mpz_t(), b.get_ui());
      break;
    case GmpOp::ShiftRight:  // a / 2^b
      if (!b.fits_ulong_p() || b.get_ui() >= abits) r = 0;
      else mpz_fdiv_q_2exp(r.get_mpz_t(), a.get_mpz_t(), b.get_ui());
      break;
    case GmpOp::Pow:
      if (a <= 1) {         // 1^b = 1 and 0^b = 0 (but 0^0 = 1), however big b is
        r = (a == 0 && b != 0) ? 0 : 1;
        break;
      }
      if (!b.fits_ulong_p()) throw NotImplemented("literals: a number too big to compute");
      // b alone first: abits * b could overflow.
      check_size(b.get_ui() > kMaxNatBytes * 8 ? b.get_ui() : abits * b.get_ui());
      mpz_pow_ui(r.get_mpz_t(), a.get_mpz_t(), b.get_ui());
      break;
    case GmpOp::Count: std::unreachable();
  }
  return x_.nat_lit(r);
}

}  // namespace cxxlean
