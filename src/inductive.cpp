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
//   check_uniform_ind_occs every occurrence of the block's types is applied
//                          to the block's parameters, as written
//   elim_nested            an auxiliary member per nested occurrence
//                          (section 9)
//   check_aux_types        each auxiliary member's type is well typed and
//                          ends in the block's universe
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
// nested inductive: section 9.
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
//
// --- 9. Nested inductive types --------------------------------------------------
//
//   inductive Tree | node : List Tree → Tree
//
// Tree occurs inside another inductive type's parameter. The kernel knows
// mutual blocks only, so it copies List for Tree, setting List's parameter α
// to Tree, and checks the mutual block
//
//   mutual
//   inductive Tree     | node : ListTree → Tree
//   inductive ListTree | nil : ListTree | cons : Tree → ListTree → ListTree
//   end
//
// The official kernel gives the copy a name, _nested.List_1, adds it to its
// environment, and renames everything back afterwards. Here the copy has no
// name: `List Tree` itself is the second member of the block (Member). Its
// constructors are List.nil and List.cons at α := Tree, and its recursor,
// which the export calls Tree.rec_1, comes out with motive_2 : List Tree →
// Sort u and rules for List.nil and List.cons, exactly as Lean prints it.
// Nothing needs renaming, and no name of ours can be taken by a declaration
// of the file (arena's nested-name-capture tries).
//
// elim_nested finds the nested occurrences: in each constructor of each
// member, an inductive type I applied to parameters that mention the block.
// A new member's constructors are scanned too, so List (Option T) also
// yields Option T (from List.cons at α := Option T); the same `I Ds` is
// copied once, else the scan would never end. Then the copies go through
// the usual checks, which settle most of what makes a nesting legal:
//
//   inductive Wrap (α : Type) : Type | mk : (α → False) → Wrap α
//   inductive C | node : Wrap C → C        Wrap's copy is Bad of section 5:
//                                          positivity rejects it
//
//   inductive F : Type → Type | mk : F Nat
//   inductive A | node : F A → A           A in an index, not a parameter:
//                                          no copy, positivity rejects it
//
// One condition is checked while copying, as there is nothing to copy:
//
//   inductive B | node : (n : Nat) → List (Fin n → B) → B
//
// List's parameter mentions the field n, and a copy ListFinB, standing
// alone, has no n. Rejected.
#include <algorithm>

#include "typecheck.hpp"

namespace cxxlean {

class AddInductive {
 public:
  AddInductive(TypeChecker& tc, uint32_t block)
      : tc_(tc), ex_(tc.ex_), x_(tc.x_), lv_(tc.lv_), block_(block), b_(ex_.blocks[block]) {}

  void operator()() {
    check_inductive_types();
    check_uniform_ind_occs();
    elim_nested();
    check_constructors();
    check_aux_types();
    find_recursors();
    init_elim_level();
    init_K_target();
    mk_rec_infos();
    declare_recursors();
  }

 private:
  // --- The members of the block ----------------------------------------------
  //
  // The types of the block, and (section 9) one auxiliary member per nested
  // occurrence such as `List Tree`. Every check below reads this table, not
  // the export's declarations. A member is used through its head, `I params`
  // with the block's parameter FVars: `Tree` (applied to the parameters) for
  // a type of the block, `List Tree` itself for an auxiliary member.
  struct Ctor {
    NameIdx name;       // Tree.node, or List.cons for an auxiliary member
    Unchecked written;  // Π (block parameters) (fields), ending in the member
    const Decl* decl;   // the export's constructor; nullptr for an auxiliary one
    Idx type = kNone;   // `written`, once check_constructors has checked it
  };
  struct Member {
    NameIdx name;              // the inductive type: Tree, or List
    std::vector<Idx> levels;   // its universe arguments
    std::vector<Idx> args;     // its parameters: the block's FVars, or `Tree` for List
    bool aux;
    Unchecked written;         // Π (block parameters) (indices), ending in a Sort
    Idx type;                  // `written`, checked (for an auxiliary member, by check_aux_types)
    uint32_t nindices;
    std::vector<Ctor> ctors{};
    const Decl* rec = nullptr;  // the export's recursor: Tree.rec, Tree.rec_1, …
  };
  Idx head(const Member& m) { return x_.mk_app(x_.constant(m.name, m.levels), m.args); }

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
    const Decl& first = ex_.decl(b_.types[0]);
    nparams_ = first.num_params;
    for (size_t t = 0; t < b_.types.size(); ++t) {
      const Decl& d = ex_.decl(b_.types[t]);
      // The export repeats these for each type; the official kernel has
      // them once for the whole block.
      if (d.lparams != first.lparams)
        throw KernelError("mutually inductive types must have the same universe parameters");
      if (d.num_params != nparams_)
        throw KernelError("number of parameters mismatch in inductive datatype declaration");

      const Idx checked = tc_.check(d.type).term;  // well typed
      uint32_t i = 0, nindices = 0;
      Idx type = tc_.whnf(checked);
      while (x_.kind(type) == ExprKind::Pi) {
        const auto [domain, body, info] = x_.binder_of(type);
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
      if (t == 0) {
        result_level_ = level;
        is_not_zero_ = lv_.is_not_zero(level);
      } else if (!lv_.is_equivalent(level, result_level_)) {
        throw KernelError("mutually inductive types must live in the same universe");
      }
      Member m{.name = d.name,
               .levels = ind_levels(),
               .args = params_,
               .aux = false,
               .written = d.type,
               .type = checked,
               .nindices = d.num_indices};
      for (NameIdx c : d.ctors) {
        const Decl* cd = tc_.find_decl(c);
        if (!cd || cd->kind != DeclKind::Ctor || cd->block != block_)
          throw KernelError(ex_.name_to_string(c) + " is not a constructor of this inductive block");
        m.ctors.push_back({.name = c, .written = cd->type, .decl = cd});
      }
      members_.push_back(m);
      real_names_.push_back(d.name);
    }
  }

  // `I.{u v}` for a block declared with universe parameters u v: the
  // parameters themselves as levels. The constructors must use the block's
  // types this way, at the very levels they are declared with.
  std::vector<Idx> ind_levels() {
    std::vector<Idx> ls;
    for (NameIdx name : ex_.decl(b_.types[0]).lparams) ls.push_back(lv_.param(name));
    return ls;
  }

  // The official check_uniform_ind_occs: in the constructors' types as
  // written, every occurrence of a type of the block is applied to the
  // block's universe parameters and to its parameters, the bound variables
  // of the first binders. Later checks look at types modulo whnf, which can
  // drop an occurrence ((fun _ => Unit) (T Nat)), so this one is syntactic.
  void check_uniform_ind_occs() {
    const std::vector<Idx> lvls = ind_levels();
    for (Member& m : members_)
      for (const Ctor& c : m.ctors) {
        std::unordered_set<uint64_t> seen;
        uniform_occs(c.written.as_written(), 0, lvls, seen, c.name);
      }
  }
  void uniform_occs(Idx e, uint32_t offset, const std::vector<Idx>& lvls, std::unordered_set<uint64_t>& seen,
                    NameIdx ctor) {
    if (!seen.insert((uint64_t{e} << 32) | offset).second) return;
    const Idx fn = x_.get_app_fn(e);
    if (x_.kind(fn) == ExprKind::Const && is_real_name(x_.const_name(fn))) {
      const AppArgs args = x_.get_app_args(e);
      if (args.size() == nparams_) {  // exactly the parameters: check them, and stop
        bool ok = offset >= nparams_;
        const std::vector<Idx> ls = x_.const_levels(fn);
        ok = ok && ls.size() == lvls.size();
        for (size_t i = 0; ok && i < ls.size(); ++i) ok = lv_.same(ls[i], lvls[i]);
        for (uint32_t i = 0; ok && i < nparams_; ++i)
          ok = x_.kind(args[i]) == ExprKind::BVar && x_.bvar_idx(args[i]) == offset - 1 - i;
        if (!ok)
          throw KernelError("invalid occurrence of datatype '" + ex_.name_to_string(x_.const_name(fn)) + "' in " +
                            ex_.name_to_string(ctor) +
                            ": it must be applied to the parameters and universe levels of the mutual declaration");
        return;
      }
      if (args.size() < nparams_)
        throw KernelError("invalid occurrence of datatype '" + ex_.name_to_string(x_.const_name(fn)) + "' in " +
                          ex_.name_to_string(ctor) + ": it must be applied to the parameters");
      // Over-applied: the parameter application is a subterm, visited below.
    }
    const ExprNode n = x_[e];
    switch (n.kind) {
      case ExprKind::App:
        uniform_occs(n.a, offset, lvls, seen, ctor);
        uniform_occs(n.b, offset, lvls, seen, ctor);
        break;
      case ExprKind::Lam:
      case ExprKind::Pi:
        uniform_occs(x_.binding_domain(e), offset, lvls, seen, ctor);
        uniform_occs(x_.binding_body(e), offset + 1, lvls, seen, ctor);
        break;
      case ExprKind::Let:
        uniform_occs(x_.let_type(e), offset, lvls, seen, ctor);
        uniform_occs(x_.let_value(e), offset, lvls, seen, ctor);
        uniform_occs(x_.let_body(e), offset + 1, lvls, seen, ctor);
        break;
      case ExprKind::Proj: uniform_occs(x_.proj_expr(e), offset, lvls, seen, ctor); break;
      case ExprKind::MData: uniform_occs(n.a, offset, lvls, seen, ctor); break;
      default: break;
    }
  }

  // --- Section 9: nested occurrences --------------------------------------------
  //
  // The official elim_nested_inductive: go through the constructors of every
  // member, the auxiliary ones too as they are added; each occurrence
  // `I Ds is` of another inductive type I whose parameters Ds mention the
  // block becomes an auxiliary member (all of I's mutual block, in fact),
  // unless one with the same I and Ds is there already.
  void elim_nested() {
    for (size_t m = 0; m < members_.size(); ++m)
      for (size_t c = 0; c < members_[m].ctors.size(); ++c) {
        Idx t = members_[m].ctors[c].written.as_written();
        for (uint32_t i = 0; i < nparams_ && x_.kind(t) == ExprKind::Pi; ++i)
          t = x_.instantiate(x_.binding_body(t), params_[i]);
        std::unordered_set<Idx> seen;
        find_nested(t, seen);
      }
  }

  // Looks for nested occurrences in `e`, outermost first, as the official
  // replace does: one found is not looked inside.
  void find_nested(Idx e, std::unordered_set<Idx>& seen) {
    if (!seen.insert(e).second) return;
    if (x_.kind(e) == ExprKind::App) {
      const Idx fn = x_.get_app_fn(e);
      const Decl* I = x_.kind(fn) == ExprKind::Const ? tc_.find_decl(x_.const_name(fn)) : nullptr;
      const AppArgs args = x_.get_app_args(e);
      if (I && I->kind == DeclKind::Induct && !is_real_name(I->name) && I->num_params <= args.size()) {
        const std::vector<Idx> ds(args.begin(), args.begin() + I->num_params);
        bool nested = false;
        for (Idx d : ds) nested = nested || has_ind_occ(d);
        if (nested) {
          // Rule 2: Ds are copied into a type of their own, where a field of
          // this constructor does not exist. (n : Nat) → List (Fin n → T).
          for (Idx d : ds)
            if (x_.loose_bvar_range(d) > 0)
              throw KernelError("invalid nested inductive datatype '" + ex_.name_to_string(I->name) +
                                "', nested inductive datatypes parameters cannot contain local variables.");
          add_aux(*I, x_.const_levels(fn), ds);
          return;
        }
      }
    }
    const ExprNode n = x_[e];
    switch (n.kind) {
      case ExprKind::App:
        find_nested(n.a, seen);
        find_nested(n.b, seen);
        break;
      case ExprKind::Lam:
      case ExprKind::Pi:
        find_nested(x_.binding_domain(e), seen);
        find_nested(x_.binding_body(e), seen);
        break;
      case ExprKind::Let:
        find_nested(x_.let_type(e), seen);
        find_nested(x_.let_value(e), seen);
        find_nested(x_.let_body(e), seen);
        break;
      case ExprKind::Proj: find_nested(x_.proj_expr(e), seen); break;
      case ExprKind::MData: find_nested(n.a, seen); break;
      default: break;
    }
  }

  // The auxiliary members for `I Ds` at universe levels `ls`: a copy of each
  // type J of I's block, with J's parameters set to Ds. Its type and its
  // constructors' types are J's with the parameters put in, then
  // Π (block parameters) put around, like the block's own. J's types are
  // checked (J comes before the block); Ds are not yet, so neither are the
  // copies: check_constructors and check_aux_types check them.
  void add_aux(const Decl& I, const std::vector<Idx>& ls, const std::vector<Idx>& ds) {
    for (const Member& m : members_)
      if (m.aux && m.name == I.name && same_args(m.levels, m.args, ls, ds)) return;
    std::vector<NameIdx> all = I.all.empty() ? std::vector<NameIdx>{I.name} : I.all;
    for (NameIdx jname : all) {
      const Decl* J = tc_.find_decl(jname);
      if (!J || !tc_.admitted(*J) || J->kind != DeclKind::Induct || J->num_params != ds.size() ||
          J->lparams.size() != ls.size())
        throw KernelError("invalid nested inductive datatype '" + ex_.name_to_string(jname) + "'");
      const Unchecked type(x_.mk_pi(params_, put_params(*J, tc_.type_of(*J), ls, ds)));
      Member m{.name = J->name,
               .levels = ls,
               .args = ds,
               .aux = true,
               .written = type,
               .type = kNone,
               .nindices = J->num_indices};
      for (NameIdx c : J->ctors) {
        const Decl* cd = tc_.find_decl(c);
        if (!cd) throw KernelError("invalid nested inductive datatype '" + ex_.name_to_string(jname) + "'");
        const Unchecked written(x_.mk_pi(params_, put_params(*cd, tc_.type_of(*cd), ls, ds)));
        m.ctors.push_back({.name = c, .written = written, .decl = nullptr});
      }
      members_.push_back(m);
    }
  }
  // The type `type` of declaration d (whose universe parameters are J's),
  // with the universe arguments `ls` and its first parameters set to `ds`.
  Idx put_params(const Decl& d, Idx type, const std::vector<Idx>& ls, const std::vector<Idx>& ds) {
    Idx t = x_.instantiate_lparams(type, d.lparams, ls, lv_);
    for (Idx a : ds) {
      if (x_.kind(t) != ExprKind::Pi) throw KernelError("invalid nested inductive datatype, ill-formed declaration");
      t = x_.instantiate(x_.binding_body(t), a);
    }
    return t;
  }
  bool same_args(const std::vector<Idx>& l1, const std::vector<Idx>& a1, const std::vector<Idx>& l2,
                 const std::vector<Idx>& a2) {
    if (l1.size() != l2.size() || a1.size() != a2.size()) return false;
    for (size_t i = 0; i < l1.size(); ++i)
      if (!lv_.same(l1[i], l2[i])) return false;
    for (size_t i = 0; i < a1.size(); ++i)
      if (!x_.is_equal(a1[i], a2[i], lv_)) return false;
    return true;
  }

  // An auxiliary member's type is well typed, and the member lives in the
  // block's universe, like any member of a mutual block: Tree : Type cannot
  // nest in a List of Props. Its type may mention the block's types, as
  // `(Tree → Nat) → Type` does for `Foo Tree f` with
  // `Foo (α : Type) : (α → Nat) → Type`; so this comes after
  // check_constructors, where they are admitted.
  void check_aux_types() {
    for (Member& m : members_) {
      if (!m.aux) continue;
      m.type = tc_.check(m.written).term;
      Idx type = m.type;
      for (uint32_t i = 0; i < nparams_; ++i) type = x_.instantiate(x_.binding_body(type), params_[i]);
      type = tc_.whnf(type);
      while (x_.kind(type) == ExprKind::Pi) type = tc_.whnf(x_.instantiate(x_.binding_body(type), local_for(type)));
      if (!lv_.is_equivalent(tc_.ensure_sort(type), result_level_))
        throw KernelError("mutually inductive types must live in the same universe");
    }
  }

  bool is_real_name(NameIdx name) const {
    return std::find(real_names_.begin(), real_names_.end(), name) != real_names_.end();
  }

  // Each constructor of each member of the block, in order. For every field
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
    tc_.visible_ = std::to_underlying(b_.types.back()) + 1;
    const Decl& first = ex_.decl(b_.types[0]);
    std::vector<bool> seen(ex_.decls.size(), false);
    size_t count = 0;
    for (size_t t = 0; t < members_.size(); ++t) {
      for (uint32_t c = 0; c < members_[t].ctors.size(); ++c) {
        Ctor& ctor = members_[t].ctors[c];
        const std::string name = ex_.name_to_string(ctor.name);
        if (const Decl* cd = ctor.decl) {
          // What the export says about the constructor must match the block.
          const uint32_t ci = std::to_underlying(ex_.index_of(*cd));
          if (seen[ci]) throw KernelError("duplicate constructor name " + name);
          seen[ci] = true;
          ++count;
          if (cd->induct != members_[t].name || cd->cidx != c || cd->num_params != nparams_ ||
              cd->lparams != first.lparams)
            throw KernelError(name + ": its induct, cidx, numParams or universe parameters do not match the block");
        }

        ctor.type = tc_.check(ctor.written).term;  // well typed
        Idx type = ctor.type;
        uint32_t i = 0;
        while (x_.kind(type) == ExprKind::Pi) {
          const auto [domain, body, info] = x_.binder_of(type);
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
        if (ctor.decl && i - nparams_ != ctor.decl->num_fields)
          throw KernelError(name + " has " + std::to_string(i - nparams_) + " fields, not the declared " +
                            std::to_string(ctor.decl->num_fields));
      }
    }
    if (count != b_.ctors.size()) throw KernelError("a constructor of the block belongs to none of its types");
  }

  // Section 5, the official check_positivity. `t` is a field's type.
  void check_positivity(Idx t, const std::string& arg) {
    t = tc_.whnf(t);
    if (!has_ind_occ(t)) return;  // not recursive
    if (x_.kind(t) == ExprKind::Pi) {
      const auto [domain, body, info] = x_.binder_of(t);
      if (has_ind_occ(domain))
        throw KernelError(arg + " has a non positive occurrence of the datatypes being declared");
      check_positivity(x_.instantiate(body, local_for(t)), arg);
      return;
    }
    if (valid_ind_app(t) >= 0) return;  // a recursive field: t : List α in cons, or ts : List Tree
    throw KernelError(arg + " contains a non valid occurrence of the datatypes being declared");
  }

  // `t` is `I params indices` for member i of the block: I at the member's
  // universe arguments, then its parameters (for a type of the block, the
  // very FVars; for `List Tree`, a term equal to `Tree`), then the right
  // number of indices, none of which mentions the block's types.
  bool is_valid_ind_app(Idx t, size_t i) {
    const Member& m = members_[i];
    const Idx fn = x_.get_app_fn(t);
    if (x_.kind(fn) != ExprKind::Const || x_.const_name(fn) != m.name) return false;
    const std::vector<Idx> ls = x_.const_levels(fn);
    if (ls.size() != m.levels.size()) return false;
    for (size_t j = 0; j < ls.size(); ++j)
      if (!lv_.same(ls[j], m.levels[j])) return false;
    const AppArgs args = x_.get_app_args(t);
    if (args.size() != m.args.size() + m.nindices) return false;
    for (size_t j = 0; j < m.args.size(); ++j) {
      if (!m.aux) {
        if (x_.kind(args[j]) != ExprKind::FVar || x_.fvar_id(args[j]) != x_.fvar_id(m.args[j])) return false;
      } else if (!x_.is_equal(args[j], m.args[j], lv_)) {
        return false;
      }
    }
    for (size_t j = m.args.size(); j < args.size(); ++j)
      if (has_ind_occ(args[j])) return false;
    return true;
  }
  // Which member of the block `t` is a valid application of, or -1.
  int valid_ind_app(Idx t) {
    for (size_t i = 0; i < members_.size(); ++i)
      if (is_valid_ind_app(t, i)) return static_cast<int>(i);
    return -1;
  }

  // Does `e` mention any type of the block?
  bool has_ind_occ(Idx e) {
    if (auto it = occ_.find(e); it != occ_.end()) return it->second;
    bool r = false;
    switch (x_.kind(e)) {
      case ExprKind::Const: r = is_real_name(x_.const_name(e)); break;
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

  // The export's recursor of each member: I.rec for a type I of the block,
  // and T.rec_1, T.rec_2, … for the auxiliary members, T the block's first
  // type.
  void find_recursors() {
    const NameIdx main = ex_.decl(b_.types[0]).name;
    uint32_t next_aux = 1;
    for (Member& m : members_) {
      const NameIdx owner = m.aux ? main : m.name;
      const std::string want = m.aux ? "rec_" + std::to_string(next_aux++) : "rec";
      for (DeclIdx r : b_.recs) {
        const NameNode& n = ex_.name(ex_.decl(r).name);
        if (n.kind == NameKind::Str && n.pre == owner && ex_.strings[n.payload] == want) m.rec = &ex_.decl(r);
      }
      if (!m.rec || m.rec->kind != DeclKind::Rec)
        throw KernelError("no recursor for " + ex_.name_to_string(owner) + "." + want);
    }
    if (b_.recs.size() != members_.size()) throw KernelError("a recursor of the block belongs to none of its types");
    const uint32_t naux = next_aux - 1;
    if (ex_.decl(b_.types[0]).num_nested != naux)
      throw KernelError(ex_.name_to_string(main) + " has " + std::to_string(naux) +
                        " nested occurrences, not the declared numNested");
  }

  // Section 7, the official elim_only_at_universe_zero: true when the
  // motives may only return Prop.
  bool elim_only_at_universe_zero() {
    if (is_not_zero_) return false;                 // never a proposition
    if (members_.size() > 1) return true;           // mutual (or nested)
    const Member& ind = members_[0];
    if (ind.ctors.size() > 1) return true;          // which constructor?
    if (ind.ctors.empty()) return false;            // False
    // One constructor: each field that is not a proof must appear among the
    // arguments of the return type.
    Idx type = ind.ctors[0].type;
    std::vector<Idx> to_check;
    for (uint32_t i = 0; x_.kind(type) == ExprKind::Pi; ++i) {
      const auto [domain, body, info] = x_.binder_of(type);
      Idx var = i < nparams_ ? params_[i] : local_for(type);
      if (i >= nparams_ && !lv_.normalizes_to_zero(tc_.ensure_sort(tc_.infer(domain)))) to_check.push_back(var);
      type = x_.instantiate(body, var);
    }
    const AppArgs args = x_.get_app_args(type);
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
    const Decl& first = ex_.decl(b_.types[0]);
    const Decl& rec = *members_[0].rec;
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
    const Member& ind = members_[0];
    K_target_ = members_.size() == 1 && lv_.normalizes_to_zero(result_level_) && ind.ctors.size() == 1 &&
                ind.ctors[0].decl->num_fields == 0;
  }

  // What the recursors are made of (section 6), as FVars: for each member
  // its indices, major premise and motive (steps 2, 4, 5), and for each of
  // its constructors the fields, the recursive ones, and the minor premise
  // (step 3). The types and the rules are both built from these lists.
  struct RecField {             // a recursive field (f : B₁ → … → Bₖ → T idx)
    Idx field;                  // f
    std::vector<Idx> xs;        // b₁ … bₖ
    uint32_t type;              // which member T is
    std::vector<Idx> indices;   // idx
  };
  struct CtorInfo {
    NameIdx name;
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
    // Steps 2, 4, 5: walk each member's type, as check_inductive_types does.
    for (size_t t = 0; t < members_.size(); ++t) {
      RecInfo info;
      Idx type = tc_.whnf(members_[t].type);
      for (uint32_t i = 0; x_.kind(type) == ExprKind::Pi; ++i) {
        const auto [domain, body, binfo] = x_.binder_of(type);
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
      info.major = x_.push_local(x_.mk_app(head(members_[t]), info.indices));
      // motive : (indices) → (t : I params indices) → Sort u
      info.motive = x_.push_local(x_.mk_pi(cat(info.indices, {info.major}), x_.sort(elim_level_)));
      infos_.push_back(info);
    }
    // Step 3: a minor premise per constructor, in the order of the block.
    for (size_t t = 0; t < members_.size(); ++t) {
      for (const Ctor& ctor : members_[t].ctors) {
        CtorInfo c{ctor.name, {}, {}, kNone};
        Idx type = ctor.type;
        for (uint32_t i = 0; x_.kind(type) == ExprKind::Pi; ++i) {
          const auto [domain, body, binfo] = x_.binder_of(type);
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
          const Idx ih = x_.app(x_.mk_app(infos_[r.type].motive, r.indices), x_.mk_app(r.field, r.xs));
          ihs.push_back(x_.push_local(x_.mk_pi(r.xs, ih)));
        }
        // The motive at the constructor: motive idx (C params fields), with
        // idx read off the constructor's return type `I params idx`, and the
        // constructor at the member's universe arguments and parameters
        // (List.cons Tree for `List Tree`).
        const Member& m = members_[t];
        const Idx ctor_app = x_.mk_app(x_.mk_app(x_.constant(ctor.name, m.levels), m.args), c.fields);
        const Idx result = x_.app(x_.mk_app(infos_[t].motive, indices_of(type, t)), ctor_app);
        c.minor = x_.push_local(x_.mk_pi(cat(c.fields, ihs), result));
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
      const auto [domain, body, info] = x_.binder_of(t);
      r.xs.push_back(local_for(t));
      t = tc_.whnf(x_.instantiate(body, r.xs.back()));
    }
    const int it = valid_ind_app(t);
    if (it < 0) return false;
    r.type = static_cast<uint32_t>(it);
    r.indices = indices_of(t, r.type);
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
      const Decl& rec = *members_[t].rec;
      const std::string name = ex_.name_to_string(rec.name);
      if (rec.lparams != members_[0].rec->lparams || rec.num_params != nparams_ ||
          rec.num_indices != info.indices.size() || rec.num_motives != infos_.size() ||
          rec.num_minors != nminors || rec.k != K_target_)
        throw KernelError(name + ": its universe parameters, numParams, numIndices, numMotives, numMinors or k "
                                 "differ from the generated recursor's");

      // Steps 4 to 6: the indices, the major premise, the motive at them.
      const Idx result = x_.app(x_.mk_app(info.motive, info.indices), info.major);
      const Idx type = x_.mk_pi(cat(cat(pre, info.indices), {info.major}), result);
      if (!x_.is_equal(rec.type.as_written(), type, lv_))
        throw KernelError(name + ": its type differs from the generated recursor's");

      // The rules: fun params motives minors fields => minor fields IHs,
      // each IH a recursive call, fun b₁ … => T.rec params motives minors
      // idx (f b₁ …).
      if (rec.rules.size() != info.ctors.size())
        throw KernelError(name + ": it should have one rule per constructor");
      for (size_t k = 0; k < info.ctors.size(); ++k) {
        const CtorInfo& c = info.ctors[k];
        std::vector<Idx> ihs;
        for (const RecField& r : c.rec_fields) {
          const Idx call = x_.mk_app(x_.mk_app(x_.constant(members_[r.type].rec->name, rec_levels_), pre), r.indices);
          ihs.push_back(x_.mk_lambda(r.xs, x_.app(call, x_.mk_app(r.field, r.xs))));
        }
        const Idx rhs = x_.mk_lambda(cat(pre, c.fields), x_.mk_app(x_.mk_app(c.minor, c.fields), ihs));
        const RecRule& rule = rec.rules[k];
        if (rule.ctor != c.name || rule.nfields != c.fields.size() || !x_.is_equal(rule.rhs.as_written(), rhs, lv_))
          throw KernelError(name + ": its rule for " + ex_.name_to_string(c.name) +
                            " differs from the generated one");
      }
    }
  }

  // The arguments of `I params idx` after the parameters, for member t.
  std::vector<Idx> indices_of(Idx e, size_t t) const {
    const AppArgs args = x_.get_app_args(e);
    return {args.begin() + members_[t].args.size(), args.end()};
  }

  // --- Building terms --------------------------------------------------------

  // The FVar for the binder of the Pi `pi`, the official mk_local_decl_for.
  // Its type drops the annotations Lean wraps around a binder's type for the
  // elaborator, so a parameter (γ : outParam (Type w)) becomes (γ : Type w),
  // as it is in the recursors Lean generates.
  Idx local_for(Idx pi) {
    return x_.push_local(consume_type_annotations(x_.binding_domain(pi)));
  }
  // outParam A, semiOutParam A, optParam A default and autoParam A tactic are
  // all A (they are definitions that return A); Lean's consumeTypeAnnotations.
  Idx consume_type_annotations(Idx e) {
    for (;;) {
      const Idx fn = x_.get_app_fn(e);
      if (x_.kind(fn) != ExprKind::Const) return e;
      const AppArgs args = x_.get_app_args(e);
      const std::string name = ex_.name_to_string(x_.const_name(fn));
      if ((name == "outParam" || name == "semiOutParam") && args.size() == 1)
        e = args[0];
      else if ((name == "optParam" || name == "autoParam") && args.size() == 2)
        e = args[0];
      else
        return e;
    }
  }

  static std::vector<Idx> cat(std::vector<Idx> a, const std::vector<Idx>& b) {
    a.insert(a.end(), b.begin(), b.end());
    return a;
  }

  TypeChecker& tc_;
  const Export& ex_;
  Exprs& x_;
  Levels& lv_;
  const uint32_t block_;
  const InductBlock& b_;

  // Found by check_inductive_types and elim_nested, used by the checks after.
  uint32_t nparams_ = 0;
  std::vector<Idx> params_;     // an FVar for each parameter
  std::vector<Member> members_;  // the block's types, then the auxiliary members
  std::vector<NameIdx> real_names_;  // the names of the block's types
  Idx result_level_ = kNone;    // the Sort every type of the block ends in
  bool is_not_zero_ = false;    // that level is never zero, whatever the parameters
  std::unordered_map<Idx, bool> occ_;  // has_ind_occ, per node

  // Found for the recursors.
  Idx elim_level_ = kNone;          // what the motives return: Sort elim_level_
  std::vector<Idx> rec_levels_;     // `I.rec.{…}`: elim level (if any), then the type's
  bool K_target_ = false;
  std::vector<RecInfo> infos_;      // one per member
};

void TypeChecker::check_inductive(uint32_t block) { AddInductive(*this, block)(); }

}  // namespace cxxlean
