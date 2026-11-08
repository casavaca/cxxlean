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
// Inductive types (with their constructors and recursors) and Quot need
// checks of their own, which come with M2; they decline for now.
#include "typecheck.hpp"

#include <algorithm>

namespace cxxlean {

void TypeChecker::check_decl(uint32_t i) {
  const Decl& d = ex_.decls[i];
  switch (d.kind) {
    case DeclKind::Induct:
    case DeclKind::Ctor:
    case DeclKind::Rec: throw NotImplemented("inductive types");
    case DeclKind::Quot: throw NotImplemented("Quot");
    default: break;
  }
  // An unsafe or partial definition may refer to itself, which needs the
  // official two-phase add; leave them for later. A safe declaration that
  // uses one is still rejected, by infer_const.
  if (d.safety != Safety::Safe) throw NotImplemented("unsafe and partial declarations");

  lparams_ = &d.lparams;
  safety_ = d.safety;
  visible_ = i;  // the declarations before this one
  infer_cache_[false].clear();

  for (size_t j = 0; j < d.lparams.size(); ++j)
    if (std::find(d.lparams.begin() + j + 1, d.lparams.end(), d.lparams[j]) != d.lparams.end())
      throw KernelError("duplicate universe parameter " + ex_.name_to_string(d.lparams[j]));

  ensure_sort(check(d.type));
  if (d.kind == DeclKind::Thm && !is_prop(d.type)) throw KernelError("the type of a theorem must be a proposition");
  if (d.kind == DeclKind::Def || d.kind == DeclKind::Thm || d.kind == DeclKind::Opaque) {
    if (!is_def_eq(check(d.value), d.type)) throw KernelError("the value's type does not match the declared type");
  }
}

}  // namespace cxxlean
