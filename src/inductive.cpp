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
//   init_elim_level        may the recursors eliminate into any Sort, or
//                          only into Prop (section 7)?
//   init_K_target          is the block a K target (section 8)?
//   mk_rec_infos           the motives, indices, major premises and minor
//                          premises of the recursors (section 6)
//   declare_recursors      the recursors' types and rules; the official
//                          kernel adds them, we compare them with the
//                          export's (section 6)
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
//
// --- 6. Recursors -------------------------------------------------------------
//
// The recursor is the only way to use a value of an inductive type: proofs
// by induction and functions by recursion are both made with it.
//
//   Nat.rec.{u} : {motive : Nat → Sort u}           -- what to build
//     → motive zero                                 -- minor premise, zero
//     → ((n : Nat) → motive n → motive (succ n))    -- minor premise, succ
//     → (t : Nat) → motive t                        -- major premise, result
//
// The recipe, for each type of a block:
//
//   1. the parameters
//   2. one motive per type of the block: its indices → the type → Sort u
//   3. one minor premise per constructor of the block: its fields, then one
//      induction hypothesis (IH) per recursive field, then the motive at the
//      constructor. The IH of a field (f : B₁ → … → Bₖ → T idx) is
//      (b₁ : B₁) → … → (bₖ : Bₖ) → motive_T idx (f b₁ … bₖ); k is 0 for a
//      plain field such as (t : List α).
//   4. the indices of this type
//   5. the major premise, a value of this type
//   6. the result, its motive at the indices and the major premise
//
// In a mutual block every recursor has all the motives and all the minor
// premises: the minor premise of Ev.succ needs Od's motive for the IH of its
// field (h : Od n). The recursors differ only in steps 4 to 6.
//
// The rules. A recursor must also compute: `double 2 = 4 := rfl` needs
// `Nat.rec … (succ k)` to become something. That is iota reduction, and each
// constructor has a rule for it, the right-hand side of an equation:
//
//   Nat.rec motive z s zero     = z
//   Nat.rec motive z s (succ n) = s n (Nat.rec motive z s n)
//
// stored as `fun motive z s n => s n (Nat.rec motive z s n)`. The rule hands
// the minor premise what its type asks for: the fields, and for each IH a
// recursive call. The type and the rules are made from the same lists (the
// fields, the recursive ones, their binders), so they agree.
//
// The export carries every recursor, type and rules. The kernel must not
// trust them: a rule `fun motive z s n => z`, or one Sort u too many in a
// type (section 7), and anything can be proved. So it makes its own, by the
// recipe, and compares: the same numbers, the same type, the same rules, up
// to the names and brackets of binders (is_equal).
//
// --- 7. Large elimination -----------------------------------------------------
//
// Which Sort may a motive return? Any, `Sort u`, for a type in Type: the
// recursor then has one more universe parameter than the type. For a
// proposition, often only Prop. Compare
//
//   inductive Or (a b : Prop) : Prop       structure And (a b : Prop) : Prop
//     | inl (h : a) : Or a b                 | intro (left : a) (right : b)
//     | inr (h : b) : Or a b
//
//   Or.rec  : … {motive : a ∨ b → Prop} …
//   And.rec : … {motive : a ∧ b → Sort u} …
//
// If Or.rec could build a Bool,
//
//   def which (t : a ∨ a) : Bool := Or.rec (fun _ => true) (fun _ => false) t
//
// then which (inl h) = true and which (inr h) = false. But proof
// irrelevance makes any two proofs of a proposition equal, inl h ≡ inr h, so
// true ≡ false. A proof must not tell its maker. That rules out a proposition
// with two constructors (which one?) and one whose constructor holds data
// (what data?), as Exists does with its witness. The official rule
// (elim_only_at_universe_zero): a proposition eliminates into any Sort only if
//
//   it is not in a mutual block,
//   it has at most one constructor, and
//   every field of that constructor is a proof, or appears as it is among
//   the arguments of the constructor's return type (then the type tells it).
//
//   And, True, Eq, False, Iff      any Sort
//   Or, Exists, Nonempty, Ev/Od    Prop only
//
// A type in `Sort u`, which is Prop when u is 0, follows the rule for
// propositions.
//
// --- 8. K -----------------------------------------------------------------------
//
// A proposition alone in its block, with one constructor and no fields (Eq,
// True), is a K target:
// a proof of it can only be that constructor, so its recursor may compute on
// a major premise that is not one yet. Eq.rec on a variable h : a = a gives
// the minor premise. Iota uses the flag; here the kernel only works it out
// and compares it with the export's.
#include <algorithm>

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
    find_recursors();
    init_elim_level();
    init_K_target();
    mk_rec_infos();
    declare_recursors();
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
            var = local_for(type);
            params_.push_back(var);
          } else {
            if (!tc_.is_def_eq(domain, x_.local(params_[i]).type))
              throw KernelError("parameters of all inductive datatypes must match");
            var = params_[i];
          }
          ++i;
        } else {
          var = local_for(type);  // an index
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
            var = local_for(type);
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
      check_positivity(x_.instantiate(body, local_for(t)), arg);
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

  // --- Recursors (sections 6 to 8) -------------------------------------------

  // The export's recursor of each type of the block: I.rec for I.
  void find_recursors() {
    for (uint32_t t : b_.types) {
      const Decl* rec = nullptr;
      for (uint32_t r : b_.recs) {
        const NameNode& n = ex_.names[ex_.decls[r].name];
        if (n.kind == NameKind::Str && n.pre == ex_.decls[t].name && ex_.strings[n.payload] == "rec")
          rec = &ex_.decls[r];
      }
      if (!rec || rec->kind != DeclKind::Rec)
        throw KernelError("no recursor for " + ex_.name_to_string(ex_.decls[t].name));
      recs_.push_back(rec);
    }
    if (b_.recs.size() != b_.types.size()) throw KernelError("a recursor of the block belongs to none of its types");
  }

  // Section 7, the official elim_only_at_universe_zero: true when the
  // motives may only return Prop.
  bool elim_only_at_universe_zero() {
    if (is_not_zero_) return false;                 // never a proposition
    if (b_.types.size() > 1) return true;           // mutual
    const Decl& ind = ex_.decls[b_.types[0]];
    if (ind.ctors.size() > 1) return true;          // which constructor?
    if (ind.ctors.empty()) return false;            // False
    // One constructor: each field that is not a proof must appear among the
    // arguments of the return type.
    Idx type = tc_.find_decl(ind.ctors[0])->type;
    std::vector<Idx> to_check;
    for (uint32_t i = 0; x_.kind(type) == ExprKind::Pi; ++i) {
      const auto [name, domain, body, info] = x_.binder_of(type);
      Idx var = i < nparams_ ? params_[i] : local_for(type);
      if (i >= nparams_ && !lv_.normalizes_to_zero(tc_.ensure_sort(tc_.infer(domain)))) to_check.push_back(var);
      type = x_.instantiate(body, var);
    }
    const std::vector<Idx> args = x_.get_app_args(type);
    for (Idx v : to_check) {
      bool found = false;
      for (Idx a : args) found = found || (x_.kind(a) == ExprKind::FVar && x_.fvar_id(a) == x_.fvar_id(v));
      if (!found) return true;  // data the type does not tell
    }
    return false;
  }

  // The motives return Sort u, u a new universe parameter, or Prop. The
  // official kernel names u itself; we take the name the export gives, the
  // recursor's first universe parameter.
  void init_elim_level() {
    const Decl& first = ex_.decls[b_.types[0]];
    const Decl& rec = *recs_[0];
    const size_t extra = elim_only_at_universe_zero() ? 0 : 1;
    if (rec.lparams.size() != first.lparams.size() + extra ||
        !std::equal(first.lparams.begin(), first.lparams.end(), rec.lparams.begin() + extra))
      throw KernelError(ex_.name_to_string(rec.name) + ": its universe parameters should be " +
                        (extra ? "a new one for the motive, then " : "") + "those of the inductive type");
    if (extra) {
      if (std::find(first.lparams.begin(), first.lparams.end(), rec.lparams[0]) != first.lparams.end())
        throw KernelError(ex_.name_to_string(rec.name) + ": duplicate universe parameter");
      elim_level_ = lv_.param(rec.lparams[0]);
      rec_levels_.push_back(elim_level_);
    } else {
      elim_level_ = Levels::zero();
    }
    for (Idx l : ind_levels()) rec_levels_.push_back(l);
  }

  // Section 8: a proposition alone in its block, with one constructor that
  // has no fields.
  void init_K_target() {
    const Decl& ind = ex_.decls[b_.types[0]];
    K_target_ = b_.types.size() == 1 && lv_.normalizes_to_zero(result_level_) && ind.ctors.size() == 1 &&
                tc_.find_decl(ind.ctors[0])->num_fields == 0;
  }

  // What the recursors are made of (section 6), as FVars: for each type its
  // indices, major premise and motive (steps 2, 4, 5), and for each of its
  // constructors the fields, the recursive ones, and the minor premise
  // (step 3). The types and the rules are both built from these lists.
  struct RecField {             // a recursive field (f : B₁ → … → Bₖ → T idx)
    Idx field;                  // f
    std::vector<Idx> xs;        // b₁ … bₖ
    uint32_t type;              // which type of the block T is
    std::vector<Idx> indices;   // idx
  };
  struct CtorInfo {
    Idx name;
    std::vector<Idx> fields;
    std::vector<RecField> rec_fields;
    Idx minor;
  };
  struct RecInfo {              // the official rec_info
    std::vector<Idx> indices;
    Idx major, motive;
    std::vector<CtorInfo> ctors;
  };

  void mk_rec_infos() {
    // Steps 2, 4, 5: walk each type, as check_inductive_types does.
    for (size_t t = 0; t < b_.types.size(); ++t) {
      RecInfo info;
      Idx type = tc_.whnf(ex_.decls[b_.types[t]].type);
      for (uint32_t i = 0; x_.kind(type) == ExprKind::Pi; ++i) {
        const auto [name, domain, body, binfo] = x_.binder_of(type);
        Idx var;
        if (i < nparams_) {
          var = params_[i];
        } else {
          var = local_for(type);
          info.indices.push_back(var);
        }
        type = tc_.whnf(x_.instantiate(body, var));
      }
      // t : I params indices
      info.major = x_.push_local(kAnon, apps(apps(ind_consts_[t], params_), info.indices));
      // motive : (indices) → (t : I params indices) → Sort u
      info.motive = x_.push_local(kAnon, mk_pi(cat(info.indices, {info.major}), x_.sort(elim_level_)));
      infos_.push_back(info);
    }
    // Step 3: a minor premise per constructor, in the order of the block.
    for (size_t t = 0; t < b_.types.size(); ++t) {
      for (Idx cname : ex_.decls[b_.types[t]].ctors) {
        CtorInfo c{cname, {}, {}, kNone};
        Idx type = tc_.find_decl(cname)->type;
        for (uint32_t i = 0; x_.kind(type) == ExprKind::Pi; ++i) {
          const auto [name, domain, body, binfo] = x_.binder_of(type);
          Idx var;
          if (i < nparams_) {
            var = params_[i];
          } else {
            var = local_for(type);
            c.fields.push_back(var);
            RecField r;
            if (is_rec_argument(var, r)) c.rec_fields.push_back(r);
          }
          type = x_.instantiate(body, var);
        }
        // An IH per recursive field: (b₁ : B₁) → … → motive_T idx (f b₁ …)
        std::vector<Idx> ihs;
        for (const RecField& r : c.rec_fields) {
          const Idx ih = x_.app(apps(infos_[r.type].motive, r.indices), apps(r.field, r.xs));
          ihs.push_back(x_.push_local(kAnon, mk_pi(r.xs, ih)));
        }
        // The motive at the constructor: motive idx (C params fields), with
        // idx read off the constructor's return type `I params idx`.
        const Idx ctor = apps(apps(x_.constant(cname, ind_levels()), params_), c.fields);
        const Idx result = x_.app(apps(infos_[t].motive, indices_of(type)), ctor);
        c.minor = x_.push_local(kAnon, mk_pi(cat(c.fields, ihs), result));
        infos_[t].ctors.push_back(c);
      }
    }
  }

  // If the field `f` is recursive, (f : B₁ → … → Bₖ → T idx), fill `r`.
  // check_positivity has made sure that any field that mentions the block
  // has this shape.
  bool is_rec_argument(Idx f, RecField& r) {
    r = {f, {}, 0, {}};
    Idx t = tc_.whnf(x_.local(f).type);
    while (x_.kind(t) == ExprKind::Pi) {
      const auto [name, domain, body, info] = x_.binder_of(t);
      r.xs.push_back(local_for(t));
      t = tc_.whnf(x_.instantiate(body, r.xs.back()));
    }
    const int it = valid_ind_app(t);
    if (it < 0) return false;
    r.type = static_cast<uint32_t>(it);
    r.indices = indices_of(t);
    return true;
  }

  // Build each recursor, its type and its rules, and compare it with the
  // export's.
  void declare_recursors() {
    // Steps 1 to 3, the start of every recursor and of every rule: the
    // parameters, all the motives, all the minor premises.
    std::vector<Idx> pre = params_;
    for (const RecInfo& info : infos_) pre.push_back(info.motive);
    size_t nminors = 0;
    for (const RecInfo& info : infos_)
      for (const CtorInfo& c : info.ctors) pre.push_back(c.minor), ++nminors;

    for (size_t t = 0; t < infos_.size(); ++t) {
      const RecInfo& info = infos_[t];
      const Decl& rec = *recs_[t];
      const std::string name = ex_.name_to_string(rec.name);
      if (rec.lparams != recs_[0]->lparams || rec.num_params != nparams_ ||
          rec.num_indices != info.indices.size() || rec.num_motives != infos_.size() ||
          rec.num_minors != nminors || rec.k != K_target_)
        throw KernelError(name + ": its universe parameters, numParams, numIndices, numMotives, numMinors or k "
                                 "differ from the generated recursor's");

      // Steps 4 to 6: the indices, the major premise, the motive at them.
      const Idx result = x_.app(apps(info.motive, info.indices), info.major);
      const Idx type = mk_pi(cat(cat(pre, info.indices), {info.major}), result);
      if (!is_equal(rec.type, type)) throw KernelError(name + ": its type differs from the generated recursor's");

      // The rules: fun params motives minors fields => minor fields IHs,
      // each IH a recursive call, fun b₁ … => T.rec params motives minors
      // idx (f b₁ …).
      if (rec.rules.size() != info.ctors.size())
        throw KernelError(name + ": it should have one rule per constructor");
      for (size_t k = 0; k < info.ctors.size(); ++k) {
        const CtorInfo& c = info.ctors[k];
        std::vector<Idx> ihs;
        for (const RecField& r : c.rec_fields) {
          const Idx call = apps(apps(x_.constant(recs_[r.type]->name, rec_levels_), pre), r.indices);
          ihs.push_back(mk_lambda(r.xs, x_.app(call, apps(r.field, r.xs))));
        }
        const Idx rhs = mk_lambda(cat(pre, c.fields), apps(apps(c.minor, c.fields), ihs));
        const RecRule& rule = rec.rules[k];
        if (rule.ctor != c.name || rule.nfields != c.fields.size() || !is_equal(rule.rhs, rhs))
          throw KernelError(name + ": its rule for " + ex_.name_to_string(c.name) +
                            " differs from the generated one");
      }
    }
  }

  // The arguments of `I params idx` after the parameters.
  std::vector<Idx> indices_of(Idx t) const {
    const std::vector<Idx> args = x_.get_app_args(t);
    return {args.begin() + nparams_, args.end()};
  }

  // --- Building terms --------------------------------------------------------

  // The FVar for the binder of the Pi `pi`, the official mk_local_decl_for.
  // Its type drops the annotations Lean wraps around a binder's type for the
  // elaborator, so a parameter (γ : outParam (Type w)) becomes (γ : Type w),
  // as it is in the recursors Lean generates.
  Idx local_for(Idx pi) {
    return x_.push_local(x_.binding_name(pi), consume_type_annotations(x_.binding_domain(pi)));
  }
  // outParam A, semiOutParam A, optParam A default and autoParam A tactic are
  // all A (they are definitions that return A); Lean's consumeTypeAnnotations.
  Idx consume_type_annotations(Idx e) {
    for (;;) {
      const Idx fn = x_.get_app_fn(e);
      if (x_.kind(fn) != ExprKind::Const) return e;
      const std::vector<Idx> args = x_.get_app_args(e);
      const std::string name = ex_.name_to_string(x_.const_name(fn));
      if ((name == "outParam" || name == "semiOutParam") && args.size() == 1)
        e = args[0];
      else if ((name == "optParam" || name == "autoParam") && args.size() == 2)
        e = args[0];
      else
        return e;
    }
  }

  Idx apps(Idx f, const std::vector<Idx>& args) {
    for (Idx a : args) f = x_.app(f, a);
    return f;
  }
  static std::vector<Idx> cat(std::vector<Idx> a, const std::vector<Idx>& b) {
    a.insert(a.end(), b.begin(), b.end());
    return a;
  }
  // (x₁ : A₁) → … → body, and fun x₁ … => body, for FVars x₁ …: the inner
  // binder is built first, then the outer variable abstracted.
  Idx mk_binding(ExprKind kind, const std::vector<Idx>& vars, Idx body) {
    for (size_t i = vars.size(); i-- > 0;) {
      const Local l = x_.local(vars[i]);
      body = x_.binder(kind, l.name, l.type, x_.abstract(body, vars[i]), BinderInfo::Default);
    }
    return body;
  }
  Idx mk_pi(const std::vector<Idx>& vars, Idx body) { return mk_binding(ExprKind::Pi, vars, body); }
  Idx mk_lambda(const std::vector<Idx>& vars, Idx body) { return mk_binding(ExprKind::Lam, vars, body); }

  // The same term, node by node, up to the names and brackets of binders
  // (the official expr_eq_fn). A generated recursor must be the export's
  // exactly; def eq would be both slower and too lenient.
  bool is_equal(Idx a, Idx b) {
    if (a == b) return true;
    const uint64_t key = (uint64_t{a} << 32) | b;
    if (equal_.count(key)) return true;
    const ExprNode &m = x_[a], &n = x_[b];
    if (m.kind != n.kind) return false;
    bool r = false;
    switch (m.kind) {
      case ExprKind::BVar: r = x_.bvar_idx(a) == x_.bvar_idx(b); break;
      case ExprKind::FVar: r = x_.fvar_id(a) == x_.fvar_id(b); break;
      case ExprKind::Sort: r = lv_.same(x_.sort_level(a), x_.sort_level(b)); break;
      case ExprKind::Const: {
        const std::vector<Idx> ls = x_.const_levels(a), ms = x_.const_levels(b);
        r = x_.const_name(a) == x_.const_name(b) && ls.size() == ms.size();
        for (size_t i = 0; r && i < ls.size(); ++i) r = lv_.same(ls[i], ms[i]);
        break;
      }
      case ExprKind::App: r = is_equal(x_.app_fn(a), x_.app_fn(b)) && is_equal(x_.app_arg(a), x_.app_arg(b)); break;
      case ExprKind::Lam:
      case ExprKind::Pi:
        r = is_equal(x_.binding_domain(a), x_.binding_domain(b)) && is_equal(x_.binding_body(a), x_.binding_body(b));
        break;
      case ExprKind::Let:
        r = is_equal(x_.let_type(a), x_.let_type(b)) && is_equal(x_.let_value(a), x_.let_value(b)) &&
            is_equal(x_.let_body(a), x_.let_body(b));
        break;
      case ExprKind::Proj:
        r = x_.proj_sname(a) == x_.proj_sname(b) && x_.proj_idx(a) == x_.proj_idx(b) &&
            is_equal(x_.proj_expr(a), x_.proj_expr(b));
        break;
      case ExprKind::NatLit:
      case ExprKind::StrLit: r = x_.lit_value(a) == x_.lit_value(b); break;
      case ExprKind::MData: r = is_equal(x_.mdata_expr(a), x_.mdata_expr(b)); break;
    }
    if (r) equal_.insert(key);
    return r;
  }

  static constexpr Idx kAnon = 0;  // the anonymous name, for the FVars we make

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

  // Found for the recursors.
  std::vector<const Decl*> recs_;   // the export's recursor of each type
  Idx elim_level_ = kNone;          // what the motives return: Sort elim_level_
  std::vector<Idx> rec_levels_;     // `I.rec.{…}`: elim level (if any), then the type's
  bool K_target_ = false;
  std::vector<RecInfo> infos_;      // one per type
  std::unordered_set<uint64_t> equal_;  // is_equal, pairs found equal
};

void TypeChecker::check_inductive(uint32_t block) { AddInductive(*this, block)(); }

}  // namespace cxxlean
