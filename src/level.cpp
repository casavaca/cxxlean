#include "level.hpp"

#include <algorithm>

namespace cxxlean {

Idx Levels::push(LevelNode n) {
  const uint64_t h = level_hash(n);
  auto same = [&](Idx o) {
    const LevelNode& m = ex_.levels[o];
    return m.kind == n.kind && m.a == n.a && m.b == n.b;
  };
  if (const Idx old = interned_.find(h, same); old != kNone) return old;
  ex_.levels.push_back(n);
  const Idx i = static_cast<Idx>(ex_.levels.size() - 1);
  interned_.insert(h, i);
  return i;
}

Idx Levels::succ(Idx l) { return push({LevelKind::Succ, l}); }
Idx Levels::max(Idx l, Idx r) { return push({LevelKind::Max, l, r}); }
Idx Levels::imax(Idx l, Idx r) { return push({LevelKind::IMax, l, r}); }
Idx Levels::param(NameIdx name) { return push({LevelKind::Param, std::to_underlying(name)}); }

Idx Levels::succ(Idx l, uint32_t k) {
  for (; k > 0; --k) l = succ(l);
  return l;
}

Idx Levels::instantiate(Idx l, const std::vector<NameIdx>& ps, const std::vector<Idx>& us) {
  const LevelNode n = ex_.levels[l];
  switch (n.kind) {
    case LevelKind::Zero: return l;
    case LevelKind::Param:
      for (size_t i = 0; i < ps.size(); ++i)
        if (ps[i] == NameIdx{n.a}) return us[i];
      return l;  // not a parameter of this constant; checking it is not our job here
    case LevelKind::Succ: {
      Idx a = instantiate(n.a, ps, us);
      return a == n.a ? l : succ(a);
    }
    case LevelKind::Max:
    case LevelKind::IMax: {
      // As the official instantiate (update_max): a max or imax that
      // changed is rebuilt with the simplifications of mk_max / mk_imax, so
      // `max u v` at u = v = 0 is `0`, not `max 0 0`. The two mean the
      // same, but recursors are compared node by node with the export's,
      // which Lean built this way: Cedar's `Map Attr Value`, whose
      // constructor holds a `List.{max u v} (α × β)`, needs it.
      Idx a = instantiate(n.a, ps, us), b = instantiate(n.b, ps, us);
      if (a == n.a && b == n.b) return l;
      return n.kind == LevelKind::Max ? mk_max(a, b) : mk_imax(a, b);
    }
  }
  return l;
}

// --- comparing ---------------------------------------------------------------

bool Levels::same(Idx a, Idx b) const {
  if (a == b) return true;
  const LevelNode &m = ex_.levels[a], &n = ex_.levels[b];
  if (m.kind != n.kind) return false;
  switch (m.kind) {
    case LevelKind::Zero: return true;
    case LevelKind::Param: return m.a == n.a;  // names are interned: same name, same id
    case LevelKind::Succ: return same(m.a, n.a);
    case LevelKind::Max:
    case LevelKind::IMax: return same(m.a, n.a) && same(m.b, n.b);
  }
  return false;
}

std::pair<Idx, uint32_t> Levels::to_offset(Idx l) const {
  uint32_t k = 0;
  while (kind(l) == LevelKind::Succ) {
    l = ex_.levels[l].a;
    ++k;
  }
  return {l, k};
}

bool Levels::is_explicit(Idx l) const { return kind(to_offset(l).first) == LevelKind::Zero; }

bool Levels::is_not_zero(Idx l) const {
  const LevelNode& n = ex_.levels[l];
  switch (n.kind) {
    case LevelKind::Zero:
    case LevelKind::Param: return false;  // u may be 0
    case LevelKind::Succ: return true;
    case LevelKind::Max: return is_not_zero(n.a) || is_not_zero(n.b);
    case LevelKind::IMax: return is_not_zero(n.b);  // imax is 0 exactly when its right side is
  }
  return false;
}

// --- building, with simplifications ----------------------------------------
//
// These two are the official mk_max / mk_imax. Each case is an equation that
// holds for every value of the parameters, used left to right.

Idx Levels::mk_max(Idx l, Idx r) {
  if (is_explicit(l) && is_explicit(r))  // max 1 3 = 3
    return to_offset(l).second >= to_offset(r).second ? l : r;
  if (same(l, r)) return l;                     // max u u = u
  if (kind(l) == LevelKind::Zero) return r;     // max 0 u = u
  if (kind(r) == LevelKind::Zero) return l;     // max u 0 = u
  const LevelNode &m = ex_.levels[l], &n = ex_.levels[r];
  if (n.kind == LevelKind::Max && (same(n.a, l) || same(n.b, l))) return r;  // max u (max u v) = max u v
  if (m.kind == LevelKind::Max && (same(m.a, r) || same(m.b, r))) return l;  // max (max u v) u = max u v
  auto [lb, lk] = to_offset(l);
  auto [rb, rk] = to_offset(r);
  if (same(lb, rb)) return lk > rk ? l : r;  // max (u+2) (u+1) = u+2
  return max(l, r);
}

Idx Levels::mk_imax(Idx l, Idx r) {
  if (is_not_zero(r)) return mk_max(l, r);  // the right side is not 0: imax is max
  if (kind(r) == LevelKind::Zero) return r;  // imax u 0 = 0
  if (is_explicit(l) && to_offset(l).second <= 1) return r;  // imax 0 u = imax 1 u = u
  if (same(l, r)) return l;                                  // imax u u = u
  return imax(l, r);
}

// --- normal form -----------------------------------------------------------

// A total order on levels, used to sort the terms of a max. Terms with the
// same base end up next to each other, ordered by their offset: u, u+1, u+2.
// Explicit numbers (base zero) come first, since Zero is the smallest kind.
bool Levels::is_norm_lt(Idx a, Idx b) const {
  if (a == b) return false;
  auto [la, ka] = to_offset(a);
  auto [lb, kb] = to_offset(b);
  if (same(la, lb)) return ka < kb;
  const LevelNode &m = ex_.levels[la], &n = ex_.levels[lb];
  if (m.kind != n.kind) return m.kind < n.kind;
  switch (m.kind) {
    case LevelKind::Param: return m.a < n.a;  // any fixed order on names will do
    case LevelKind::Max:
    case LevelKind::IMax: return !same(m.a, n.a) ? is_norm_lt(m.a, n.a) : is_norm_lt(m.b, n.b);
    default: return false;  // Zero: same(la, lb) held above; Succ: to_offset removed it
  }
}

// `max a (max b c)` gives a, b, c.
void Levels::push_max_args(Idx l, std::vector<Idx>& out) const {
  const LevelNode& n = ex_.levels[l];
  if (n.kind == LevelKind::Max) {
    push_max_args(n.a, out);
    push_max_args(n.b, out);
  } else {
    out.push_back(l);
  }
}

// a, b, c gives `max a (max b c)`, simplifying as it goes.
Idx Levels::mk_max(const std::vector<Idx>& args) {
  Idx r = args.back();
  for (size_t i = args.size() - 1; i > 0; --i) r = mk_max(args[i - 1], r);
  return r;
}

// The normal form of `l`:
//
//   * Write `l` as `base + k`. A param or zero is already normal.
//   * `imax a b`: normalize both sides, then simplify with mk_imax. When that
//     turns it into a max, put `k` back and normalize the whole max again, so
//     that its terms are merged and sorted with the others. The official
//     kernel stops before this step and can keep a covered term:
//     `max (max u (w+1)) (max (u+1) (v+1))` keeps `u` there.
//   * `max ...`: flatten the max into its terms and normalize each one; sort
//     them; drop every term that another one covers; add `k` back to each
//     term (`(max a b) + 1` is `max (a+1) (b+1)`) and rebuild the max.
//
// A term is covered when there is a larger one with the same base: `u` by
// `u+2`. A number `n` is covered by any `v + m` with `m >= n`, since `v` is at
// least 0.
//
// The normal form is still not complete. `max (imax u v) v` and `imax u v`
// are equal: both are 0 when v = 0, and `max u v` otherwise. But they
// normalize to different trees, so is_equivalent says they differ. Deciding
// such cases needs a case split on whether `v` is 0, which the official kernel
// does not do either. Saying "differ" for equal levels is safe: it can only
// make the checker reject, never accept something wrong.
Idx Levels::normalize(Idx l) {
  const auto [r, k] = to_offset(l);
  const LevelNode n = ex_.levels[r];
  switch (n.kind) {
    case LevelKind::Zero:
    case LevelKind::Param: return l;
    case LevelKind::Succ: return l;  // unreachable: to_offset removed every succ
    case LevelKind::IMax: {
      const Idx m = mk_imax(normalize(n.a), normalize(n.b));
      // When mk_imax turned it into a max, normalize that max as a whole, so
      // that its terms are merged and sorted with the others (and `k` goes
      // inside). The official kernel stops here and keeps `max a b` as is.
      if (kind(m) == LevelKind::Max) return normalize(succ(m, k));
      return succ(m, k);
    }
    case LevelKind::Max: break;
  }

  std::vector<Idx> terms, args;
  push_max_args(r, terms);
  for (Idx t : terms) push_max_args(normalize(t), args);
  std::sort(args.begin(), args.end(), [this](Idx a, Idx b) { return is_norm_lt(a, b); });

  // The numbers come first; keep only the largest, and drop it too if a
  // later term covers it.
  size_t i = 0;
  if (is_explicit(args[0])) {
    while (i + 1 < args.size() && is_explicit(args[i + 1])) ++i;
    const uint32_t biggest = to_offset(args[i]).second;
    for (size_t j = i + 1; j < args.size(); ++j) {
      if (to_offset(args[j]).second >= biggest) {
        ++i;
        break;
      }
    }
  }

  // Among terms with the same base (next to each other after sorting), keep
  // the one with the largest offset, which is the last.
  std::vector<Idx> kept{args[i]};
  for (++i; i < args.size(); ++i) {
    if (same(to_offset(kept.back()).first, to_offset(args[i]).first))
      kept.back() = args[i];
    else
      kept.push_back(args[i]);
  }

  for (Idx& t : kept) t = succ(t, k);
  return mk_max(kept);
}

bool Levels::is_equivalent(Idx a, Idx b) { return same(a, b) || same(normalize(a), normalize(b)); }

// The official is_geq_core, on normal forms. Each case is one reason why
// l1 ≥ l2 holds:
//   l2 is zero, or the same as l1;
//   l2 = max a b, and l1 ≥ a and l1 ≥ b;
//   l1 = max a b, and a ≥ l2 or b ≥ l2;
//   l2 = imax a b, and l1 ≥ a and l1 ≥ b (imax a b is at most max a b);
//   l1 = imax a b, and b ≥ l2 (imax a b is at least b);
//   l1 = u+k and l2 = u+j on the same base u (or l2 a plain number j), k ≥ j;
//   l1 = a+k and l2 = b+k with the same k > 0, and a ≥ b.
bool Levels::is_geq_core(Idx l1, Idx l2) {
  if (same(l1, l2) || kind(l2) == LevelKind::Zero) return true;
  const LevelNode m = ex_.levels[l1], n = ex_.levels[l2];
  if (n.kind == LevelKind::Max) return is_geq(l1, n.a) && is_geq(l1, n.b);
  if (m.kind == LevelKind::Max && (is_geq(m.a, l2) || is_geq(m.b, l2))) return true;
  if (n.kind == LevelKind::IMax) return is_geq(l1, n.a) && is_geq(l1, n.b);
  if (m.kind == LevelKind::IMax) return is_geq(m.b, l2);
  const auto [b1, k1] = to_offset(l1);
  const auto [b2, k2] = to_offset(l2);
  if (same(b1, b2) || kind(b2) == LevelKind::Zero) return k1 >= k2;
  if (k1 == k2 && k1 > 0) return is_geq(b1, b2);
  return false;
}

bool Levels::is_geq(Idx l1, Idx l2) { return is_geq_core(normalize(l1), normalize(l2)); }

bool Levels::normalizes_to_zero(Idx l) const {
  const LevelNode& n = ex_.levels[l];
  switch (n.kind) {
    case LevelKind::Zero: return true;
    case LevelKind::Param:
    case LevelKind::Succ: return false;
    case LevelKind::Max: return normalizes_to_zero(n.a) && normalizes_to_zero(n.b);
    case LevelKind::IMax: return normalizes_to_zero(n.b);  // imax a 0 = 0
  }
  return false;
}

}  // namespace cxxlean
