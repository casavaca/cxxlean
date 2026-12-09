// Type inference: given a term, compute its type.
//
// There are two modes, as in the official kernel. `check` computes the type
// and checks that the term is well typed: in `f a` the type of `a` must be
// definitionally equal to the domain of f, a binder's domain must be a type,
// a universe parameter must be declared, and so on. `infer` (the official
// `infer_only` mode) skips those checks and only computes the type the term
// has if it is well typed; def eq uses it on terms that were checked before.
//
// Each rule is the typing rule of the same name:
//
//   Sort    Sort u : Sort (u+1)
//   Const   c.{us} : (type of c) with its universe parameters set to us
//   FVar    x : A, as recorded when x was made
//   App     f : (x : A) → B  gives  f a : B[x := a]
//   Lam     b : B under x : A  gives  (fun x : A => b) : (x : A) → B
//   Pi      A : Sort u, and B : Sort v under x : A,
//           give  ((x : A) → B) : Sort (imax u v)
//   Let     v : T, and b : B under x : T := v,
//           give  (let x : T := v; b) : B[x := v]
//   Proj    p : S params  gives  p.i : (type of field i of S.mk), with the
//           parameters put in and earlier fields read off p (see infer_proj)
#pragma once

#include <array>
#include <initializer_list>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <utility>

#include "cache.hpp"
#include "expr.hpp"
#include "level.hpp"
#include "sha256.hpp"

namespace cxxlean {

// The input is ill-typed: the verdict is Reject.
struct KernelError : std::runtime_error {
  using std::runtime_error::runtime_error;
};

// The input needs something the checker cannot do yet: the verdict is Decline.
struct NotImplemented : std::runtime_error {
  using std::runtime_error::runtime_error;
};

// The Nat functions the kernel computes with GMP when their arguments are
// literals, as the official reduce_nat does (literal.cpp): Nat.sub 5 3 is
// 2 at once, instead of unfolding Nat.sub three times.
//
// Each function is a GmpOp, and everything about it is found by the op,
// never by a number: its name (gmp_name), whether it is Lean's own
// (gmp_trusted, which checks the fingerprint of the declaration of that
// name), and what GMP computes (the switch in reduce_nat). So the name
// that is trusted and the operation that is computed cannot drift apart:
// were Nat.sub's name checked but Nat.mul computed for it, 5 - 3 would be
// 15, and `decide` could prove something false. A GmpOp missing from
// gmp_name does not compile, and one missing from reduce_nat's switch is
// warned about (-Wswitch).
enum class GmpOp : uint8_t {
  Add, Sub, Mul, Div, Mod, Gcd, Beq, Ble, Land, Lor, Xor, ShiftLeft, ShiftRight, Pow,
  Count,
};
inline constexpr size_t kNumGmpOps = std::to_underlying(GmpOp::Count);

constexpr const char* gmp_name(GmpOp op) {
  switch (op) {
    case GmpOp::Add: return "Nat.add";
    case GmpOp::Sub: return "Nat.sub";
    case GmpOp::Mul: return "Nat.mul";
    case GmpOp::Div: return "Nat.div";
    case GmpOp::Mod: return "Nat.mod";
    case GmpOp::Gcd: return "Nat.gcd";
    case GmpOp::Beq: return "Nat.beq";
    case GmpOp::Ble: return "Nat.ble";
    case GmpOp::Land: return "Nat.land";
    case GmpOp::Lor: return "Nat.lor";
    case GmpOp::Xor: return "Nat.xor";
    case GmpOp::ShiftLeft: return "Nat.shiftLeft";
    case GmpOp::ShiftRight: return "Nat.shiftRight";
    case GmpOp::Pow: return "Nat.pow";
    case GmpOp::Count: break;
  }
  std::unreachable();
}

// Every GmpOp, for a loop: for (GmpOp op : kGmpOps).
inline constexpr auto kGmpOps = [] {
  std::array<GmpOp, kNumGmpOps> all{};
  for (size_t k = 0; k < kNumGmpOps; ++k) all[k] = static_cast<GmpOp>(k);
  return all;
}();
// Every name is there, so the loop over kGmpOps covers every function.
static_assert([] {
  for (GmpOp op : kGmpOps) gmp_name(op);
  return true;
}());

// A term that check found well typed, and its type.
struct Checked {
  Idx term, type;
};

class TypeChecker {
 public:
  explicit TypeChecker(Export& ex) : ex_(ex), lv_(ex), x_(ex) {
    // Poisoned build (export.hpp): CXXLEAN_NO_CACHE=1 checks with every
    // cache off. The verdicts must be the same; only the time may differ.
    if (kPoison && std::getenv("CXXLEAN_NO_CACHE")) caches_.switch_off_all();
  }

  // The type of `e`, which must be closed (free variables are fine) and
  // well typed: a term of an admitted declaration (type_of, value_of), one
  // check returned, or one the kernel made from those (a subterm, an
  // instance, a whnf, a type).
  Idx infer(Idx e) { return infer_type_core(e, true); }
  // Checks that a term of the file is well typed, inside the declaration
  // that check_decl set up, and gives it to infer, whnf and def eq.
  Checked check(Unchecked e) {
    const Idx term = e.as_written();
    return {term, infer_type_core(term, false)};
  }

  // Checks declaration i of the export, as the official kernel's
  // environment::add_* does. Throws KernelError when it is wrong, and
  // NotImplemented when it needs something not written yet. See decl.cpp.
  void check_decl(DeclIdx i);

  // `e` computed at its head until no rule applies (weak head normal form).
  // See whnf.cpp.
  Idx whnf(Idx e);

  // Definitional equality: do `t` and `s` compute to the same thing? Both
  // must be closed. See defeq.cpp.
  bool is_def_eq(Idx t, Idx s);

  // The fingerprint of declaration i: a hash of everything it means,
  // including what it uses. See fingerprint.cpp.
  Hash decl_fingerprint(DeclIdx i);

  // Diagnostics, as the official kernel's `diagnostics` option: when set,
  // counts each delta unfolding of a constant and each recursor or Quot
  // reduction, by name, into *counts.
  void count_unfolds(std::unordered_map<NameIdx, uint64_t>* counts) { unfold_counts_ = counts; }

  Exprs& exprs() { return x_; }
  Levels& levels() { return lv_; }

 private:
  // Every cache, by CacheId (cache.hpp).
  Caches caches_;

  // The declaration with this name, or nullptr.
  const Decl* find_decl(NameIdx name) const {
    auto it = ex_.decl_by_name.find(name);
    return it == ex_.decl_by_name.end() ? nullptr : &ex_.decl(it->second);
  }
  // A declaration the one being checked may refer to: one before it in the
  // file, as the official kernel adds them to its environment one at a time
  // (check_decl, and check_inductive for a block's own types).
  bool admitted(const Decl& d) const { return std::to_underlying(ex_.index_of(d)) < visible_; }
  // The terms of an admitted declaration. The kernel checked them before
  // admitting it (or, for a recursor or Quot, built their equals and
  // compared), so infer, whnf and def eq may use them. The test build checks
  // that d is admitted.
  Idx type_of(const Decl& d) const { return ensure_admitted(d).type.as_written(); }
  Idx value_of(const Decl& d) const { return ensure_admitted(d).value.as_written(); }
  Idx rhs_of(const Decl& rec, const RecRule& rule) const {
    ensure_admitted(rec);
    return rule.rhs.as_written();
  }
  const Decl& ensure_admitted(const Decl& d) const {
    if (kPoison && !admitted(d)) poison_failed("the terms of a declaration not admitted yet");
    return d;
  }
  // An inductive type with one constructor, no indices, and no recursive
  // field: a structure such as `Prod` or `Unit`.
  static bool is_non_rec_structure(const Decl& d) {
    return d.kind == DeclKind::Induct && d.ctors.size() == 1 && d.num_indices == 0 && !d.is_rec;
  }
  // `type : Prop`. `type` must be a type.
  bool is_prop(Idx type) { return is_prop_level(ensure_sort(infer(type))); }
  // `Sort u` is Prop.
  bool is_prop_level(Idx u);

  Idx infer_type_core(Idx e, bool infer_only);
  Idx infer_const(Idx e, bool infer_only);
  Idx infer_app(Idx e, bool infer_only);
  void check_arg(Idx a, Idx domain);
  Idx infer_lambda(Idx e, bool infer_only);
  Idx infer_pi(Idx e, bool infer_only);
  Idx infer_proj(Idx e, bool infer_only);
  Idx infer_let(Idx e, bool infer_only);
  // Every universe parameter in `l` is one the declaration declares.
  void check_level(Idx l) const;

  void check_decl_core(DeclIdx i);
  static constexpr size_t kMaxDeclTerms = size_t{1} << 26;

  // collect.cpp: dropping, in the middle of a long computation, the terms
  // it no longer uses. A loop opens a Region on entry and calls collect at
  // its head with the terms it holds; see collect.cpp for why that is safe.
  struct Region {
    Exprs::Mark mark;
    size_t next;  // collect when the table reaches this size
  };
  Region open_region() const { return {x_.mark(), ex_.exprs.size() + kRegionMin}; }
  void collect(Region& r, std::initializer_list<Idx*> roots) {
    if (ex_.exprs.size() >= r.next) collect_core(r, roots);
  }
  void collect_core(Region& r, std::initializer_list<Idx*> roots);
  // Poisoned (export.hpp), regions collect after a few hundred new nodes,
  // so that the small tests collect often too.
  static constexpr size_t kRegionMin = kPoison ? 256 : size_t{4} << 20;

  // inductive.cpp: checks the inductive block `block` of the export.
  // AddInductive, the official add_inductive_fn, does the work.
  void check_inductive(uint32_t block);
  friend class AddInductive;
  // A yes-or-no question asked once, the first time it is needed, and then
  // remembered: NotYet until then. Is Nat the usual inductive type? Is the
  // declaration of Nat.add Lean's own?
  enum class Known : uint8_t { NotYet, Yes, No };
  // literal.cpp: Nat and String literals.
  struct LitConsts {
    bool found = false;
    static constexpr NameIdx kNo = NameIdx::None;
    NameIdx nat = kNo, zero = kNo, succ = kNo, string = kNo, of_list = kNo, chr = kNo, of_nat = kNo, list = kNo,
            nil = kNo, cons = kNo;
    // Whether Nat, and String with Char and List, are the usual types.
    Known nat_ok = Known::NotYet, string_ok = Known::NotYet;
    NameIdx bool_true = kNo, bool_false = kNo;
    NameIdx eager_reduce = kNo;  // eagerReduce, a hint (infer_app)
    // By GmpOp: the name of each function (None if absent), and whether its
    // fingerprint is Lean's own (gmp_trusted).
    NameIdx ops[kNumGmpOps] = {};
    Known trusted[kNumGmpOps] = {};
  };
  bool gmp_trusted(GmpOp op);
  const LitConsts& lit_consts();
  const Decl* visible_decl(NameIdx name) const;
  void check_nat_type();
  void check_string_type();
  Idx infer_lit(Idx e);
  Idx nat_lit_to_constructor(Idx e);
  Idx string_lit_to_constructor(Idx e);
  bool is_nat_zero(Idx t);
  Idx is_nat_succ(Idx t);
  Idx reduce_nat(Idx e);
  LitConsts lit_;
  // Literals opened one layer so far in this declaration (nat_lit_to_constructor,
  // is_nat_succ). GMP does the arithmetic of trusted Nat functions; this
  // counts what is left, structural recursion on literals (List.get! at
  // index n opens n). Past kLitSteps the declaration declines rather than
  // recurse on a huge literal without end. Arena's magma tests take some
  // 250000 steps (the official kernel's own count).
  uint64_t lit_steps_ = 0;
  static constexpr uint64_t kLitSteps = 10000000;
  void count_lit_step();

  // fingerprint.cpp.
  uint32_t member_index(DeclIdx d) const;
  Hash level_fp(Idx l);
  Hash expr_fp(Idx e, uint32_t block);
  Hash block_fp(uint32_t b);
  void ref_fp(struct Hasher& h, NameIdx name, uint32_t block);
  void header_fp(struct Hasher& h, const Decl& d);
  // Where decl_fingerprint is with each declaration. Computing: it is on the
  // way, so meeting the declaration again is a cycle.
  enum class FpState : uint8_t { NotYet, Computing, Done };
  std::vector<FpState> fp_state_;
  std::vector<Hash> fp_;
  std::unordered_map<uint64_t, Hash> expr_fp_;  // key: (block + 1) << 32 | node
  std::unordered_map<Idx, Hash> level_fp_;
  std::unordered_map<uint32_t, Hash> block_fp_;
  // These caches outlive the declaration being checked, so they may only
  // hold nodes that do too: those made before it began (check_decl drops
  // the rest). decl_start_ is the table sizes when the current, or the
  // last, declaration began; before the first one, every node is older.
  // After a declaration it stays as it was, which errs on the safe side: a
  // node made since, outside any declaration, is refused, though it lasts.
  Exprs::Mark decl_start_{SIZE_MAX, SIZE_MAX, 0, 0, 0};
  void ensure_lasting(Idx node, size_t start, const char* what) const {
    if (node >= start) throw std::logic_error(std::string("fingerprint of a ") + what + " the declaration made");
  }

  // quot.cpp: the four built-in constants of quotient types.
  void check_quot(DeclIdx i);
  void check_eq_type(DeclIdx i);
  // The declaration with this name among those before `before`.
  const Decl* find_visible(const std::string& name, DeclIdx before) const;

  // The level `u` of a type that must be a Sort, and the Pi node of a type
  // that must be a function type. Both are the official kernel's names. `t`
  // may only reduce to that shape, as `T` does after `def T := Type`, so
  // they put `t` in whnf first.
  Idx ensure_sort(Idx t);
  Idx ensure_pi(Idx t);

  // whnf.cpp. With cheap_proj, whnf_core reduces the structure under a
  // projection with whnf_core instead of whnf, so without unfolding
  // definitions; def eq uses that to stay lazy.
  Idx whnf_core(Idx e, bool cheap_proj = false);
  Idx reduce_proj(Idx e, bool cheap_proj);
  Idx reduce_proj_core(Idx c, NameIdx sname, uint32_t idx);
  Idx reduce_recursor(Idx e);
  Idx inductive_reduce_rec(Idx e);
  Idx quot_reduce_rec(Idx e);
  Idx to_cnstr_when_K(const Decl& rec, NameIdx induct, Idx e);
  NameIdx major_induct(const Decl& rec);
  std::unordered_map<NameIdx, NameIdx> major_induct_;  // per recursor; only names, so never reclaimed
  Idx to_cnstr_when_structure(const Decl& rec, NameIdx induct, Idx e);
  const Decl* is_delta(Idx e) const;
  Idx unfold_definition(Idx e);
  Idx instantiate_value_lparams(const Decl& d, Idx c);
  Idx lparams_of(Idx e, const Decl& d, Idx c, uint32_t which);

  // defeq.cpp. LBool is a yes / no / "this test cannot tell".
  enum class LBool : uint8_t { False, True, Undef };
  enum class Step : uint8_t { Continue, Unknown, Equal, Different };
  bool is_def_eq_core(Idx t, Idx s);
  LBool quick_is_def_eq(Idx t, Idx s);
  bool is_def_eq_binding(Idx t, Idx s);
  bool is_def_eq_levels(Idx t_fn, Idx s_fn);
  bool is_def_eq_args(Idx t, Idx s);
  bool is_def_eq_app(Idx t, Idx s);
  LBool is_def_eq_proof_irrel(Idx t, Idx s);
  bool try_eta_expansion_core(Idx t, Idx s);
  bool try_eta_expansion(Idx t, Idx s) { return try_eta_expansion_core(t, s) || try_eta_expansion_core(s, t); }
  bool try_eta_struct_core(Idx t, Idx s);
  bool try_eta_struct(Idx t, Idx s) { return try_eta_struct_core(t, s) || try_eta_struct_core(s, t); }
  bool is_unit_like(Idx type);
  bool is_def_eq_unit_like(Idx t, Idx s);
  LBool is_def_eq_offset(Idx t, Idx s);
  LBool try_string_lit_expansion(Idx t, Idx s);
  LBool lazy_delta_reduction(Idx& t, Idx& s);
  Step lazy_delta_reduction_step(Idx& t, Idx& s);
  Idx try_unfold_proj_app(Idx e);
  bool lazy_delta_proj_reduction(Idx& t, Idx& s, NameIdx sname, uint32_t idx);

  Export& ex_;
  Levels lv_;
  Exprs x_;

  // The official m_eager_reduce: set while checking an argument written
  // `eagerReduce _ a` (infer_app). Lean's decide and grind wrap in it the
  // facts their proofs compute; def eq then computes Nat arithmetic with
  // GMP even on terms with free variables (let variables, mostly), which it
  // otherwise leaves to lazy unfolding.
  bool eager_reduce_ = false;
  bool is_bool_true(Idx e) { return x_.kind(e) == ExprKind::Const && x_.const_name(e) == lit_consts().bool_true; }

  std::unordered_map<NameIdx, uint64_t>* unfold_counts_ = nullptr;
  void record_unfold(NameIdx name) {
    if (unfold_counts_) ++(*unfold_counts_)[name];
  }

  // The declaration being checked (set by check_decl): its universe
  // parameters, its safety, and how many declarations it may refer to (those
  // before it in the file). Before the first check_decl, all of them: the
  // unit tests build declarations by hand and use them directly.
  const std::vector<NameIdx>* lparams_ = nullptr;
  Safety safety_ = Safety::Safe;
  uint32_t visible_ = UINT32_MAX;
};

}  // namespace cxxlean
