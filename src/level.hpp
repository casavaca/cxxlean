// Universe levels: building them, and deciding when two are equal.
//
// A level is built from `zero`, `succ`, `max`, `imax` and parameters `u`.
// `imax u v` is `max u v`, except that it is `zero` when `v` is `zero`; it is
// the level of `(x : A) → B` with `A : Sort u` and `B : Sort v`, so that a
// function into a proposition is again a proposition.
//
// `succ`, `max` and `imax` build exactly what they are given, so one level can
// be written many ways: `max 1 1`, `1`, `max 0 1`. Two levels are equal when
// they normalize to the same tree (`is_equivalent`). As in the official
// kernel, the normal form is a max of "base + k" terms, sorted, with every
// term that another one covers dropped. It is not complete: some levels that
// are equal for every value of their parameters still normalize apart (see
// the comment on normalize).
#pragma once

#include <cstdint>
#include <utility>
#include <vector>

#include "export.hpp"
#include "intern.hpp"

namespace cxxlean {

class Levels {
 public:
  // New levels go to the end of the export's level table, like new expressions.
  explicit Levels(Export& ex) : ex_(ex) {}

  const LevelNode& operator[](Idx l) const { return ex_.levels[l]; }
  LevelKind kind(Idx l) const { return ex_.levels[l].kind; }
  NameIdx param_name(Idx l) const { return NameIdx{ex_.levels[l].a}; }  // of a Param

  // --- building, exactly as written (the official mk_*_core) ---------------
  static constexpr Idx zero() { return 0; }  // export id 0 is always zero
  Idx succ(Idx l);
  Idx max(Idx l, Idx r);
  Idx imax(Idx l, Idx r);
  Idx succ(Idx l, uint32_t k);  // succ applied k times
  Idx param(NameIdx name);      // the universe parameter with this name

  // --- building, with the obvious simplifications ---------------------------
  // `max 1 2 = 2`, `max u u = u`, `max 0 u = u`, `max (u+1) u = u+1`, ...
  Idx mk_max(Idx l, Idx r);
  // `imax u (v+1) = max u (v+1)`, `imax u 0 = 0`, `imax 1 u = u`, ...
  Idx mk_imax(Idx l, Idx r);

  // `l` with each parameter `ps[i]` replaced by `us[i]`. This gives a
  // universe-polymorphic constant its levels: `List.{u}` used as `List.{0}`.
  Idx instantiate(Idx l, const std::vector<NameIdx>& ps, const std::vector<Idx>& us);

  // --- comparing -------------------------------------------------------------
  // Same tree, node by node. Different indices can hold the same tree: a
  // level the checker makes is shared with the levels made before it in
  // the same declaration, not with the export's. (The official `operator==`.)
  bool same(Idx a, Idx b) const;
  // `u+3` is `(u, 3)`; a level that is not a succ is `(l, 0)`.
  std::pair<Idx, uint32_t> to_offset(Idx l) const;
  // `succ^k zero`, a plain number.
  bool is_explicit(Idx l) const;
  // Known to be at least 1 for every value of the parameters.
  bool is_not_zero(Idx l) const;

  Idx normalize(Idx l);
  bool is_equivalent(Idx a, Idx b);
  // `l1 ≥ l2` for every value of the parameters. Like is_equivalent, it
  // compares normal forms, and can miss some cases that hold.
  bool is_geq(Idx l1, Idx l2);
  // `l` is zero for every value of the parameters: `Sort l` is Prop.
  bool normalizes_to_zero(Idx l) const;

  // Drops the levels made after the first `n` (TypeChecker::check_decl).
  // Poisoned build (export.hpp): they stay as dead levels, as in
  // Exprs::truncate, until kPoisonRoom of them have piled up.
  void truncate(size_t n) {
    if (kPoison && poison_floor_ == SIZE_MAX) poison_floor_ = n;
    if (kPoison && ex_.levels.size() - poison_floor_ < kPoisonRoom) {
      for (size_t l = n; l < ex_.levels.size(); ++l) kill(ex_.levels.raw(l));
    } else {
      ex_.levels.resize(kPoison ? poison_floor_ : n);
    }
    interned_.reset();
  }

 private:
  Idx push(LevelNode n);
  static uint64_t level_hash(const LevelNode& n) { return mix(mix(static_cast<uint64_t>(n.kind), n.a), n.b); }
  Interner interned_;  // hash-consing, as for expressions (intern.hpp)
  bool is_norm_lt(Idx a, Idx b) const;
  bool is_geq_core(Idx l1, Idx l2);
  void push_max_args(Idx l, std::vector<Idx>& out) const;
  Idx mk_max(const std::vector<Idx>& args);

  Export& ex_;
  static constexpr size_t kPoisonRoom = size_t{1} << 22;
  size_t poison_floor_ = SIZE_MAX;
};

}  // namespace cxxlean
