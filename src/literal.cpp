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
constexpr Idx kAnon = 0;
}  // namespace

// The constants literals are made of, found by name once (or kNone).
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
    }
  }
  return lit_;
}

// The declaration named `name`, if the current declaration may use it.
const Decl* TypeChecker::visible_decl(Idx name) const {
  if (name == kNone) return nullptr;
  auto it = ex_.decl_by_name.find(name);
  return it == ex_.decl_by_name.end() || it->second >= visible_ ? nullptr : &ex_.decls[it->second];
}

// Nat is `inductive Nat : Type | zero : Nat | succ : Nat → Nat`.
void TypeChecker::check_nat_type() {
  const LitConsts& c = lit_consts();
  const Decl* nat = visible_decl(c.nat);
  if (!nat) throw KernelError("a Nat literal needs Nat declared before it");
  if (lit_.nat_ok == 0) {
    const Idx Nat = x_.constant(c.nat, {});
    const Decl* zero = find_decl(c.zero);
    const Decl* succ = find_decl(c.succ);
    const bool ok = nat->kind == DeclKind::Induct && nat->lparams.empty() && nat->num_params == 0 &&
                    nat->num_indices == 0 && nat->ctors.size() == 2 && nat->ctors[0] == c.zero &&
                    nat->ctors[1] == c.succ && x_.is_equal(nat->type, x_.sort(lv_.succ(Levels::zero())), lv_) &&
                    zero && x_.is_equal(zero->type, Nat, lv_) && succ &&
                    x_.is_equal(succ->type, x_.arrow(Nat, Nat), lv_);
    lit_.nat_ok = ok ? 1 : 2;
  }
  if (lit_.nat_ok == 2) throw NotImplemented("literals: Nat is not the usual inductive type");
}

// String.ofList : List Char → String, Char.ofNat : Nat → Char, and List with
// its nil and cons, all declared before the current declaration.
void TypeChecker::check_string_type() {
  check_nat_type();
  const LitConsts& c = lit_consts();
  for (Idx n : {c.string, c.of_list, c.chr, c.of_nat, c.list, c.nil, c.cons})
    if (!visible_decl(n)) throw KernelError("a String literal needs String, Char and List declared before it");
  if (lit_.string_ok == 0) {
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
      const Idx alpha = x_.push_local(kAnon, type_u);
      const Idx list_a = x_.app(x_.constant(c.list, {u}), alpha);
      const Decl* nil = find_decl(c.nil);
      const Decl* cons = find_decl(c.cons);
      ok = x_.is_equal(list->type, x_.arrow(type_u, type_u), lv_) && nil->lparams == list->lparams &&
           cons->lparams == list->lparams && x_.is_equal(nil->type, x_.mk_pi({alpha}, list_a), lv_) &&
           x_.is_equal(cons->type, x_.mk_pi({alpha}, x_.arrow(alpha, x_.arrow(list_a, list_a))), lv_);
    }
    ok = ok && x_.is_equal(find_decl(c.string)->type, type, lv_) && x_.is_equal(find_decl(c.chr)->type, type, lv_) &&
         x_.is_equal(find_decl(c.of_list)->type, x_.arrow(list_char, String), lv_) &&
         x_.is_equal(find_decl(c.of_nat)->type, x_.arrow(Nat, Char), lv_);
    lit_.string_ok = ok ? 1 : 2;
  }
  if (lit_.string_ok == 2) throw NotImplemented("literals: String, Char or List are not the usual ones");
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
  const mpz_class v(x_.lit_value(e));
  if (v == 0) return x_.constant(lit_.zero, {});
  return x_.app(x_.constant(lit_.succ, {}), x_.nat_lit(mpz_class(v - 1).get_str()));
}

// "abc" is String.ofList [Char.ofNat 97, Char.ofNat 98, Char.ofNat 99], the
// characters read as UTF-8 code points.
Idx TypeChecker::string_lit_to_constructor(Idx e) {
  check_string_type();
  const std::string& s = x_.lit_value(e);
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
    r = x_.mk_app(cons, {x_.app(of_nat, x_.nat_lit(std::to_string(cps[i]))), r});
  return x_.app(x_.constant(lit_.of_list, {}), r);
}

// 0, or Nat.zero.
bool TypeChecker::is_nat_zero(Idx t) {
  if (x_.kind(t) == ExprKind::NatLit) return x_.lit_value(t) == "0";
  return x_.kind(t) == ExprKind::Const && x_.const_name(t) == lit_consts().zero;
}

// For n + 1 written as a literal or as Nat.succ n: n. kNone otherwise.
Idx TypeChecker::is_nat_succ(Idx t) {
  if (x_.kind(t) == ExprKind::NatLit) {
    if (x_.lit_value(t) == "0") return kNone;
    count_lit_step();
    return x_.nat_lit(mpz_class(mpz_class(x_.lit_value(t)) - 1).get_str());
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

// Nat.succ n with n a literal (or Nat.zero): the literal n + 1. kNone
// otherwise. (The official reduce_nat; the arithmetic comes next.)
Idx TypeChecker::reduce_nat(Idx e) {
  if (x_.kind(e) != ExprKind::App) return kNone;
  const Idx f = x_.app_fn(e);
  if (x_.kind(f) != ExprKind::Const || x_.const_name(f) != lit_consts().succ || lit_.succ == kNone) return kNone;
  const Idx arg = whnf(x_.app_arg(e));
  if (x_.kind(arg) == ExprKind::NatLit) {
    check_nat_type();
    return x_.nat_lit(mpz_class(mpz_class(x_.lit_value(arg)) + 1).get_str());
  }
  if (is_nat_zero(arg)) {
    check_nat_type();
    return x_.nat_lit("1");
  }
  return kNone;
}

}  // namespace cxxlean
