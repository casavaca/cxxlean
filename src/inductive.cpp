// Inductive types: the official kernel's inductive.cpp (add_inductive_fn).
//
// An `inductive` declaration adds a type, its constructors, and a recursor.
// The values of the type are exactly what the constructors build:
//
//   inductive Nat : Type
//     | zero : Nat
//     | succ : Nat → Nat
//
// --- Parameters and indices ------------------------------------------------
//
// The binders of the type split in two: the first numParams are parameters,
// the rest are indices.
//
//   inductive Vec (α : Type) : Nat → Type
//     | nil  : Vec α 0
//     | cons : α → Vec α n → Vec α (n+1)
//
// α is a parameter: every constructor returns `Vec α _` with α as it is, so
// it is fixed once for the whole declaration. The Nat is an index: it is a
// position that each constructor fills with a term of its own (0, n+1). So
// the declaration defines a whole family of types, Vec α 0, Vec α 1, …, at
// once, and each constructor says which member it builds. Vec α 0 has only
// nil; Vec α 3 has only cons. Such a type is an inductive family.
//
// Only a prefix of the binders can be parameters: one number, numParams,
// says where they end. (Lean writes them before the colon, and promotes the
// leading binders after the colon that no constructor changes.)
//
// Equality is a family too:
//
//   inductive Eq {α : Sort u} (a : α) : α → Prop
//     | refl : Eq a a
//
// Parameters α and a, one index, which refl fills with a: so `Eq a b` has a
// value only when b is a.
//
// --- Universes: which fields a type may hold -------------------------------
//
// Step 0. A universe is a list of its members:
//
//   Prop:    True, False, 1 = 1, …
//   Type:    Nat, Bool, List Nat, Nat → Nat, …
//   Type 1:  Type, Nat → Type, List Type, …
//
// Type is not in its own list; it is in the list of Type 1. (That is the
// Sort rule, Sort k : Sort (k+1): infer puts each Sort one list up.)
//
// Step 1. Write out a constructor's full type, with every binder Lean added
// for you. The first numParams binders are the parameters; the rest are the
// fields, what a value built by this constructor holds.
//
//   inductive H : Type → Bool → Type     -- no parameters
//     | mk  : (β : Type) → H β true
//     | nat : H Nat false
//
//   H.mk : (β : Type) → H β true          -- one field, β
//
//   inductive List (α : Type) : Type     -- one parameter, α
//   List.cons : {α : Type} →              -- parameter: not a field
//               (h : α) → (t : List α) →  -- two fields
//               List α
//
// Step 2. For each field (x : A), find the list A is in: infer the type of
// A, which is some Sort.
//
//   List.cons   (h : α)     α : Type      in Type's list
//               (t : List α) List α : Type in Type's list
//   H.mk        (β : Type)  Type : Type 1  in Type 1's list
//
// Step 3. Compare with the list I is declared in. `inductive I : Type` puts
// I in Type's list, so the type of each field must be in that list too, or
// in a lower one. List passes; H fails, as Type is only in Type 1's list.
// Declared as `H : Type → Bool → Type 1`, it would pass.
//
// More fields, for `inductive I : Type`:
//
//   (f : Nat → Nat)     Nat → Nat is in Type's list: fine
//   (xs : List Bool)    List Bool is in Type's list: fine
//   (g : Bool → Type)   only in the list of Type 1: rejected
//
// Why. Without the rule, a value of I could hold any member of Type's list,
// I itself included; a list that holds itself gives Girard's paradox. A
// field that is itself a type, like β, is the case that forces I a level
// up. A parameter does not: it is given from outside, not held.
//
// A proposition (I : Prop) may have fields of any type: Prop is
// impredicative, as in the Pi rule with imax.
//
// In the code (check_constructors, next): step 1 is the walk down the
// constructor's Pi, step 2 is ensure_type on each field's domain, step 3
// compares levels with is_geq.
//
// --- The checks --------------------------------------------------------------
//
// The official kernel checks a block (one `inductive`, or several mutual
// ones) in this order, with the official names:
//
//   check_inductive_types  each type is well typed and is a Pi that ends in
//                          a Sort; the types of a block share their
//                          parameters and their universe
//
// Constructors, positivity and recursors come next.
#include "typecheck.hpp"

namespace cxxlean {

class AddInductive {
 public:
  AddInductive(TypeChecker& tc, const InductBlock& b) : tc_(tc), ex_(tc.ex_), x_(tc.x_), lv_(tc.lv_), b_(b) {}

  void operator()() { check_inductive_types(); }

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
      if (t == 0) {
        result_level_ = level;
        is_not_zero_ = lv_.is_not_zero(level);
      } else if (!lv_.is_equivalent(level, result_level_)) {
        throw KernelError("mutually inductive types must live in the same universe");
      }
    }
  }

  TypeChecker& tc_;
  const Export& ex_;
  Exprs& x_;
  Levels& lv_;
  const InductBlock& b_;

  // Found by check_inductive_types, used by the checks after it.
  uint32_t nparams_ = 0;
  std::vector<Idx> params_;  // an FVar for each parameter
  Idx result_level_ = kNone;  // the Sort every type of the block ends in
  bool is_not_zero_ = false;  // that level is never zero, whatever the parameters
};

void TypeChecker::check_inductive(uint32_t block) { AddInductive(*this, ex_.blocks[block])(); }

}  // namespace cxxlean
