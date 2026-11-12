// Checking a declaration: the official kernel's environment::add_axiom,
// add_definition, add_theorem and add_opaque (environment.cpp).
//
// The kernel adds declarations to its environment one at a time, in file
// order, and checks each against the ones before it:
//
//   * its universe parameters are distinct;
//   * its type is well typed, and is a type (its own type is a Sort);
//   * a theorem's type is a proposition;
//   * a definition's, theorem's or opaque's value is well typed, and its type
//     is definitionally equal to the declared type.
//
// An inductive type, its constructors and its recursor are checked together,
// as one block, when the block's first type comes up (inductive.cpp). The
// four constants of quotient types are compared with the kernel's own
// (quot.cpp).
#include "typecheck.hpp"

#include <algorithm>

namespace cxxlean {

// Checking a declaration makes many terms (instantiated bodies, whnf
// results, …) that nothing needs once it is done: the declaration itself is
// made of the export's terms. So everything made during it is dropped, with
// the caches that point at it. Memory then stays at what one declaration
// needs, instead of growing with the file.
void TypeChecker::check_decl(DeclIdx i) {
  const Exprs::Mark m = x_.mark();
  decl_start_ = m;
  auto reclaim = [&] {
    x_.truncate(m);
    lv_.truncate(m.levels);
    infer_cache_[0].reset();
    infer_cache_[1].reset();
    whnf_cache_.reset();
    whnf_core_cache_.reset();
    lparams_cache_.reset();
    eqv_success_.reset();
    eqv_failure_.reset();
  };
  // A declaration whose terms fill the table past kMaxDeclTerms (about
  // 0.8 GB of nodes), even with collect.cpp dropping what it can, declines
  // instead of exhausting memory. The number is arbitrary: no export we
  // have comes near it, and it can be raised when one needs more.
  x_.set_limit(m.exprs + kMaxDeclTerms);
  try {
    check_decl_core(i);
  } catch (const TooManyTerms& e) {
    reclaim();
    throw NotImplemented(e.what());
  } catch (...) {
    reclaim();
    throw;
  }
  reclaim();
}

void TypeChecker::check_decl_core(DeclIdx i) {
  const Decl& d = ex_.decl(i);
  // An unsafe or partial definition may refer to itself, which needs the
  // official two-phase add; leave them for later. A safe declaration that
  // uses one is still rejected, by infer_const.
  if (d.safety != Safety::Safe) throw NotImplemented("unsafe and partial declarations");

  lparams_ = &d.lparams;
  safety_ = d.safety;
  visible_ = std::to_underlying(i);  // the declarations before this one
  infer_cache_[false].reset();
  lit_steps_ = 0;

  for (size_t j = 0; j < d.lparams.size(); ++j)
    if (std::find(d.lparams.begin() + j + 1, d.lparams.end(), d.lparams[j]) != d.lparams.end())
      throw KernelError("duplicate universe parameter " + ex_.name_to_string(d.lparams[j]));

  if (d.kind == DeclKind::Quot) {
    check_quot(i);
    return;
  }
  // The whole block is checked at its first type; its other declarations
  // were checked with it.
  if (d.kind == DeclKind::Induct || d.kind == DeclKind::Ctor || d.kind == DeclKind::Rec) {
    if (i == ex_.blocks.at(d.block).types[0]) check_inductive(d.block);
    return;
  }

  const Checked type = check(d.type);
  const Idx level = ensure_sort(type.type);
  if (d.kind == DeclKind::Thm && !is_prop_level(level)) throw KernelError("the type of a theorem must be a proposition");
  if (d.kind == DeclKind::Def || d.kind == DeclKind::Thm || d.kind == DeclKind::Opaque) {
    if (!is_def_eq(check(d.value).type, type.term))
      throw KernelError("the value's type does not match the declared type");
  }
}

}  // namespace cxxlean
