// Inductive types: the official kernel's inductive.cpp (add_inductive_fn).
//
// --- 0. Universes are lists ---------------------------------------------------
//
// A universe is a list of its members:
//
//   Prop:    True, False, 1 = 1, …
//   Type:    Nat, Bool, List Nat, Nat → Nat, …
//   Type 1:  Type, Nat → Type, List Type, …
//
// `A : Sort k` says that A is in the list of Sort k. Type is not in its own
// list; it is in the list of Type 1. That is the Sort rule,
// Sort k : Sort (k+1).
//
// --- 1. An inductive declaration adds a type to a list ------------------------
//
//   inductive Nat : Type
//     | zero : Nat
//     | succ : Nat → Nat
//
// adds Nat to the list of Type, with its constructors zero and succ and a
// recursor Nat.rec. The values of Nat are exactly what the constructors
// build. What a constructor takes is what its values hold: its fields. succ
// has one field, a Nat; zero has none.
//
// --- 2. What a type may hold --------------------------------------------------
//
// For each field (x : A) of each constructor, find the list A is in: infer
// the type of A, which is some Sort. It must be the list the inductive type
// is declared in, or a lower one. For `inductive I : Type`:
//
//   (n : Nat)           Nat is in Type's list: fine
//   (f : Nat → Nat)     fine
//   (xs : List Bool)    fine
//   (g : Bool → Type)   only in the list of Type 1: rejected
//   (β : Type)          Type is only in the list of Type 1: rejected
//
// Why: without the rule, a value of I could hold any member of Type's list,
// I itself included, and a list that holds itself gives Girard's paradox. A
// field that is itself a type, like β, is what forces I up to Type 1.
//
// A proposition (I : Prop) may have fields of any type: Prop is
// impredicative, as in the Pi rule with imax.
//
// In the code (check_constructors, next): walk down the constructor's Pi;
// ensure_type on each field's domain finds its list; is_geq compares.
//
// --- 3. Parameters and indices ------------------------------------------------
//
// The binders of the type split in two: the first numParams are parameters,
// the rest are indices.
//
//   inductive List (α : Type) : Type
//     | nil  : List α
//     | cons : α → List α → List α
//
// α is a parameter: every constructor returns `List α` with α as it is. It
// is fixed once, outside, so it is not a field. In full,
//
//   List.cons : {α : Type} →               -- parameter
//               (h : α) → (t : List α) →   -- fields
//               List α
//
// so List can stay in Type although α : Type. The fields of a constructor
// are its binders after the parameters.
//
//   inductive Vec (α : Type) : Nat → Type
//     | nil  : Vec α 0
//     | cons : α → Vec α n → Vec α (n+1)
//
// The Nat is an index: a position that each constructor fills with a term
// of its own (0, n+1). So Vec defines a whole family of types, Vec α 0,
// Vec α 1, …, at once, and each constructor says which member it builds:
// Vec α 0 has only nil, Vec α 3 only cons. Such a type is an inductive
// family. Equality is one:
//
//   inductive Eq {α : Sort u} (a : α) : α → Prop
//     | refl : Eq a a
//
// Parameters α and a, one index, which refl fills with a: so `Eq a b` has a
// value only when b is a.
//
// Which binders are parameters. One number, numParams, says where they
// end, so they are a prefix. Lean writes them before the colon, and
// promotes the leading binders after the colon that every constructor
// leaves as they are:
//
//   inductive L : Type → Type     -- α written after the colon, but no
//     | nil  : L α                -- constructor changes it: promoted,
//     | cons : α → L α → L α      -- numParams = 1
//
// A binder that cannot be promoted stays an index, and a constructor that
// fills it with a variable takes that variable as a field:
//
//   inductive H : Type → Bool → Type
//     | mk  : (β : Type) → H β true   -- β here, Nat below: an index
//     | nat : H Nat false
//
// H.mk holds β, so by section 2, H must be declared in Type 1.
//
// numParams is not worked out by the kernel: Lean's elaborator decides it
// (promotion included) and the export states it, with numIndices, for each
// type. The kernel checks that the numbers fit: the type has numParams
// binders and then numIndices more (check_inductive_types), and each
// constructor returns the parameters as they are (check_constructors).
//
// --- 4. Mutual blocks ---------------------------------------------------------
//
//   mutual
//   inductive Ev : Nat → Prop             -- n is even
//     | zero : Ev 0
//     | succ : Od n → Ev (n+1)
//   inductive Od : Nat → Prop             -- n is odd
//     | succ : Ev n → Od (n+1)
//   end
//
// Ev's constructors use Od and Od's use Ev, so neither can come first. They
// are declared together, as one block, and the export puts the block on one
// line: types [Ev, Od], constructors [Ev.zero, Ev.succ, Od.succ], recursors
// [Ev.rec, Od.rec]. A single `inductive` is a block of one type, so the code
// handles blocks only.
//
// The types of a block must have
//
//   the same universe parameters    all .{u}, or all none
//   the same parameters             a parameter is fixed once, outside,
//                                   for the whole block
//   the same Sort                   all in Prop, or all in Type, …
//
// and may have different indices. Because the parameters are shared,
// check_inductive_types makes one FVar per parameter, for the first type,
// and opens every other type with the same FVars; so the α in Ev's
// constructors and the α in Od's are one variable.
//
// A block may have no way to start: here A needs a B and B needs an A,
//
//   mutual
//   inductive A : Type | mk : B → A
//   inductive B : Type | mk : A → B
//   end
//
// so no value can ever be built. That is fine: A and B are empty types,
// like False. The kernel promises only that the values are exactly what the
// constructors build. (With A : Type and B : Prop the block is rejected, for
// a different reason: the Sorts differ.)
//
// --- The checks ---------------------------------------------------------------
//
// The official kernel checks a block (one `inductive`, or several mutual
// ones) in this order, with the official names:
//
//   check_inductive_types  each type is well typed and is a Pi that ends in
//                          a Sort; the types of a block share their
//                          parameters and their universe
//   check_constructors     each constructor is well typed, starts with the
//                          parameters, has fields that fit the universe
//                          (section 2) and occur positively (below), and
//                          returns one of the block's types
//
// Recursors come next.
//
// --- 5. Positivity ------------------------------------------------------------
//
// In the type of each field, the types being declared may occur only at the
// far right: the field's type is either free of them, or
// `B₁ → … → Bₖ → T params indices` with no T in any Bᵢ. So a field may give
// out T's, (Nat → T), but never take one in, (T → T), (Nat → T → T),
// ((T → Nat) → Nat). A field that takes T in breaks the logic:
//
//   inductive Bad : Type
//     | mk : (Bad → False) → Bad
//
//   def f : Bad → False := fun b => match b with | mk g => g b
//   f (mk f) : False
//
// and with (T → T), the same trick gives a term whose whnf never ends.
//
// A field such as (List T), with T inside another inductive type, is a
// nested inductive. Lean turns it into a mutual block first; that comes
// with M3, and such blocks decline for now.
#include "typecheck.hpp"

namespace cxxlean {

class AddInductive {
 public:
  AddInductive(TypeChecker& tc, uint32_t block)
      : tc_(tc), ex_(tc.ex_), x_(tc.x_), lv_(tc.lv_), block_(block), b_(ex_.blocks[block]) {}

  void operator()() {
    check_inductive_types();
    for (uint32_t t : b_.types)
      if (ex_.decls[t].num_nested > 0) throw NotImplemented("nested inductive types");
    check_constructors();
  }

 private:
  // Walk down the type of each inductive type in the block:
  //
  //   Vec : (α : Type) → Nat → Type
  //         ^^^^^^^^^^   ^^^   ^^^^
  //         parameter    index the Sort it ends in
  //
  // The first numParams binders are the parameters. They become FVars, made
  // once, for the first type; every other type of a mutual block must have
  // the same parameters, and is opened with the same FVars. The binders after
  // them are the indices, whose number must be the declared numIndices. What
  // is left must be a Sort, and all types of a block end in the same one.
  void check_inductive_types() {
    const Decl& first = ex_.decls[b_.types[0]];
    nparams_ = first.num_params;
    for (size_t t = 0; t < b_.types.size(); ++t) {
      const Decl& d = ex_.decls[b_.types[t]];
      // The export repeats these for each type; the official kernel has
      // them once for the whole block.
      if (d.lparams != first.lparams)
        throw KernelError("mutually inductive types must have the same universe parameters");
      if (d.num_params != nparams_)
        throw KernelError("number of parameters mismatch in inductive datatype declaration");

      tc_.check(d.type);  // well typed
      uint32_t i = 0, nindices = 0;
      Idx type = tc_.whnf(d.type);
      while (x_.kind(type) == ExprKind::Pi) {
        const auto [name, domain, body, info] = x_.binder_of(type);
        Idx var;
        if (i < nparams_) {
          if (t == 0) {
            var = x_.push_local(name, domain);
            params_.push_back(var);
          } else {
            if (!tc_.is_def_eq(domain, x_.local(params_[i]).type))
              throw KernelError("parameters of all inductive datatypes must match");
            var = params_[i];
          }
          ++i;
        } else {
          var = x_.push_local(name, domain);  // an index
          ++nindices;
        }
        type = tc_.whnf(x_.instantiate(body, var));
      }
      if (i != nparams_) throw KernelError("number of parameters mismatch in inductive datatype declaration");
      if (nindices != d.num_indices)
        throw KernelError("the type of " + ex_.name_to_string(d.name) + " has " + std::to_string(nindices) +
                          " indices, not the declared " + std::to_string(d.num_indices));

      const Idx level = tc_.ensure_sort(type);
      ind_consts_.push_back(x_.constant(d.name, ind_levels()));
      if (t == 0) {
        result_level_ = level;
        is_not_zero_ = lv_.is_not_zero(level);
      } else if (!lv_.is_equivalent(level, result_level_)) {
        throw KernelError("mutually inductive types must live in the same universe");
      }
    }
  }

  // `I.{u v}` for a block declared with universe parameters u v: the
  // parameters themselves as levels. The constructors must use the block's
  // types this way, at the very levels they are declared with.
  std::vector<Idx> ind_levels() {
    std::vector<Idx> ls;
    for (Idx name : ex_.decls[b_.types[0]].lparams) ls.push_back(lv_.param(name));
    return ls;
  }

  // Each constructor of each type of the block, in order. For every field
  // (the binders after the parameters):
  //
  //   List.cons : {α : Type} → (h : α) → (t : List α) → List α
  //               ^^^^^^^^^^   ^^^^^^^^^^^^^^^^^^^^^^^   ^^^^^^
  //               parameter:   fields: universe and      return type:
  //               same type as positivity checks         I params indices
  //               the block's
  //
  // The constructor's own type is walked as written, without whnf, as the
  // official kernel does: the parameters, fields and return type must be
  // there for all to see.
  void check_constructors() {
    // The constructors may use the block's types, but not each other.
    tc_.visible_ = b_.types.back() + 1;
    const Decl& first = ex_.decls[b_.types[0]];
    std::vector<bool> seen(ex_.decls.size(), false);
    size_t count = 0;
    for (size_t t = 0; t < b_.types.size(); ++t) {
      const Decl& ind = ex_.decls[b_.types[t]];
      for (uint32_t c = 0; c < ind.ctors.size(); ++c) {
        // What the export says about the constructor must match the block.
        const Decl* cd = tc_.find_decl(ind.ctors[c]);
        const std::string name = ex_.name_to_string(ind.ctors[c]);
        if (!cd || cd->kind != DeclKind::Ctor || cd->block != block_)
          throw KernelError(name + " is not a constructor of this inductive block");
        const uint32_t ci = static_cast<uint32_t>(cd - ex_.decls.data());
        if (seen[ci]) throw KernelError("duplicate constructor name " + name);
        seen[ci] = true;
        ++count;
        if (cd->induct != ind.name || cd->cidx != c || cd->num_params != nparams_ ||
            cd->lparams != first.lparams)
          throw KernelError(name + ": its induct, cidx, numParams or universe parameters do not match the block");

        tc_.check(cd->type);  // well typed
        Idx type = cd->type;
        uint32_t i = 0;
        while (x_.kind(type) == ExprKind::Pi) {
          const auto [bname, domain, body, info] = x_.binder_of(type);
          const std::string arg = "arg #" + std::to_string(i + 1) + " of " + name;
          Idx var;
          if (i < nparams_) {
            if (!tc_.is_def_eq(domain, x_.local(params_[i]).type))
              throw KernelError(arg + " does not match the inductive type's parameters");
            var = params_[i];
          } else {
            // Section 2: the list the field's type is in, against the
            // block's. A proposition may hold anything.
            const Idx field_level = tc_.ensure_sort(tc_.infer(domain));
            if (!lv_.is_geq(result_level_, field_level) && !lv_.normalizes_to_zero(result_level_))
              throw KernelError("universe level of the type of " + arg + " is too big for the inductive type");
            check_positivity(domain, arg);
            var = x_.push_local(bname, domain);
          }
          type = x_.instantiate(body, var);
          ++i;
        }
        if (!is_valid_ind_app(type, t)) throw KernelError("invalid return type for " + name);
        if (i - nparams_ != cd->num_fields)
          throw KernelError(name + " has " + std::to_string(i - nparams_) + " fields, not the declared " +
                            std::to_string(cd->num_fields));
      }
    }
    if (count != b_.ctors.size()) throw KernelError("a constructor of the block belongs to none of its types");
  }

  // Section 5, the official check_positivity. `t` is a field's type.
  void check_positivity(Idx t, const std::string& arg) {
    t = tc_.whnf(t);
    if (!has_ind_occ(t)) return;  // not recursive
    if (x_.kind(t) == ExprKind::Pi) {
      const auto [name, domain, body, info] = x_.binder_of(t);
      if (has_ind_occ(domain))
        throw KernelError(arg + " has a non positive occurrence of the datatypes being declared");
      check_positivity(x_.instantiate(body, x_.push_local(name, domain)), arg);
      return;
    }
    if (valid_ind_app(t) >= 0) return;  // a recursive field, such as t : List α in cons
    // T inside another inductive type: (List T). A nested inductive, which
    // Lean turns into a mutual block first; not done yet.
    const Decl* head = x_.kind(x_.get_app_fn(t)) == ExprKind::Const
                           ? tc_.find_decl(x_.const_name(x_.get_app_fn(t)))
                           : nullptr;
    if (head && head->kind == DeclKind::Induct) throw NotImplemented("nested inductive types");
    throw KernelError(arg + " contains a non valid occurrence of the datatypes being declared");
  }

  // `t` is `I params indices` for type number i of the block: I at the
  // block's universe parameters, then the parameters exactly (the very
  // FVars), then the right number of indices, none of which mentions the
  // block's types.
  bool is_valid_ind_app(Idx t, size_t i) {
    const Idx fn = x_.get_app_fn(t);
    if (x_.kind(fn) != ExprKind::Const || x_.const_name(fn) != x_.const_name(ind_consts_[i])) return false;
    const std::vector<Idx> ls = x_.const_levels(fn), want = x_.const_levels(ind_consts_[i]);
    for (size_t j = 0; j < ls.size(); ++j)
      if (!lv_.same(ls[j], want[j])) return false;
    const std::vector<Idx> args = x_.get_app_args(t);
    if (args.size() != nparams_ + ex_.decls[b_.types[i]].num_indices) return false;
    for (uint32_t j = 0; j < nparams_; ++j)
      if (x_.kind(args[j]) != ExprKind::FVar || x_.fvar_id(args[j]) != x_.fvar_id(params_[j])) return false;
    for (size_t j = nparams_; j < args.size(); ++j)
      if (has_ind_occ(args[j])) return false;
    return true;
  }
  // Which type of the block `t` is a valid application of, or -1.
  int valid_ind_app(Idx t) {
    for (size_t i = 0; i < ind_consts_.size(); ++i)
      if (is_valid_ind_app(t, i)) return static_cast<int>(i);
    return -1;
  }

  // Does `e` mention any type of the block?
  bool has_ind_occ(Idx e) {
    if (auto it = occ_.find(e); it != occ_.end()) return it->second;
    bool r = false;
    switch (x_.kind(e)) {
      case ExprKind::Const:
        for (Idx c : ind_consts_) r = r || x_.const_name(e) == x_.const_name(c);
        break;
      case ExprKind::App: r = has_ind_occ(x_.app_fn(e)) || has_ind_occ(x_.app_arg(e)); break;
      case ExprKind::Lam:
      case ExprKind::Pi: r = has_ind_occ(x_.binding_domain(e)) || has_ind_occ(x_.binding_body(e)); break;
      case ExprKind::Let:
        r = has_ind_occ(x_.let_type(e)) || has_ind_occ(x_.let_value(e)) || has_ind_occ(x_.let_body(e));
        break;
      case ExprKind::Proj: r = has_ind_occ(x_.proj_expr(e)); break;
      case ExprKind::MData: r = has_ind_occ(x_.mdata_expr(e)); break;
      default: break;  // BVar, FVar, Sort, literals
    }
    return occ_[e] = r;
  }

  TypeChecker& tc_;
  const Export& ex_;
  Exprs& x_;
  Levels& lv_;
  const uint32_t block_;
  const InductBlock& b_;

  // Found by check_inductive_types, used by the checks after it.
  uint32_t nparams_ = 0;
  std::vector<Idx> params_;  // an FVar for each parameter
  std::vector<Idx> ind_consts_;  // `I.{us}` for each type of the block
  Idx result_level_ = kNone;  // the Sort every type of the block ends in
  bool is_not_zero_ = false;  // that level is never zero, whatever the parameters
  std::unordered_map<Idx, bool> occ_;  // has_ind_occ, per node
};

void TypeChecker::check_inductive(uint32_t block) { AddInductive(*this, block)(); }

}  // namespace cxxlean
