// Collecting garbage in the middle of a declaration.
//
// check_decl drops every term a declaration made once it is done
// (decl.cpp). That is not enough for a declaration that computes a lot,
// such as a proof by `decide` that evaluates a program: its whnf makes
// millions of terms one step after another, and each step leaves the
// previous one behind. They pile up until the declaration ends.
//
// The same idea works on a smaller scale. A loop that computes, like the
// one in whnf, remembers the size of the table when it starts (its Region)
// and, at the head of the loop, keeps only what it still holds:
//
//   Region r = open_region();
//   t = e
//   loop:
//     collect(r, {&t})      // drop what t no longer uses
//     t = one step of t
//
// A function can do the same on its way out: when infer_type_core returns
// the type t of e, what it made on the way is garbage except t
// (typecheck.cpp). The roots are then what it returns.
//
// Why this is safe. The caller of whnf, and its caller, hold terms that
// existed before whnf started, so they are older than the region and stay
// where they are. Inside the region, at the loop head, the steps have all
// returned: the only term of the region still in use is t. So the region
// can keep what t reaches and drop the rest (Exprs::compact). Loops nest,
// as whnf calls whnf on a recursor's major premise; each collects its own
// region only, which is above its callers' regions, like a stack.
//
// The caches point at terms too. They do not keep a term alive: an entry
// whose key or value is dropped is dropped with it, and the others follow
// their terms down. The cost is that a dropped term computed again later is
// computed afresh. (The official kernel's caches keep their terms alive,
// which is why it needs 4 GB on arena's magma-list-pair-n21.)
//
// When. Compacting walks what is kept and the caches, so it is worth doing
// only when much more has been made since: at first after kRegionMin new
// terms, then whenever the region has grown by what the last compaction
// kept plus the size of the caches. Each made term then pays a constant
// share of the work, and small computations never collect at all.
#include "typecheck.hpp"

#include <algorithm>

namespace cxxlean {

namespace {

template <class Map>
void relocate_map(Map& cache, const Exprs::Relocation& moved) {
  Map out;
  out.reserve(cache.size());
  for (const auto& [k, v] : cache) {
    const Idx k2 = moved(k), v2 = moved(v);
    if (k2 != kNone && v2 != kNone) out.emplace(k2, v2);
  }
  cache.swap(out);
}

// A cache whose key is a node and 32 more bits (lparams_of in whnf.cpp).
void relocate_keyed(std::unordered_map<uint64_t, Idx>& cache, const Exprs::Relocation& moved) {
  std::unordered_map<uint64_t, Idx> out;
  out.reserve(cache.size());
  for (const auto& [k, v] : cache) {
    const Idx c = moved(static_cast<Idx>(k >> 32)), v2 = moved(v);
    if (c != kNone && v2 != kNone) out.emplace((uint64_t{c} << 32) | (k & 0xFFFFFFFFu), v2);
  }
  cache.swap(out);
}

// The pairs of def eq's caches (pair_key in defeq.cpp). Kept nodes keep
// their order, so a pair's smaller node stays the smaller one.
void relocate_pairs(std::unordered_set<uint64_t>& cache, const Exprs::Relocation& moved) {
  std::unordered_set<uint64_t> out;
  out.reserve(cache.size());
  for (uint64_t key : cache) {
    const Idx a = moved(static_cast<Idx>(key >> 32)), b = moved(static_cast<Idx>(key));
    if (a != kNone && b != kNone) out.insert((uint64_t{a} << 32) | b);
  }
  cache.swap(out);
}

}  // namespace

void TypeChecker::collect_core(Region& r, std::initializer_list<Idx*> roots) {
  Exprs::Relocation moved;
  if (!x_.compact(r.mark, std::vector<Idx*>(roots), moved)) {
    r.next = ex_.exprs.size() + kRegionMin;  // a new variable is in use: try again later
    return;
  }
  relocate_map(infer_cache_[0], moved);
  relocate_map(infer_cache_[1], moved);
  relocate_map(whnf_cache_, moved);
  relocate_map(whnf_core_cache_, moved);
  relocate_keyed(lparams_cache_, moved);
  relocate_pairs(eqv_success_, moved);
  relocate_pairs(eqv_failure_, moved);
  const size_t caches = infer_cache_[0].size() + infer_cache_[1].size() + whnf_cache_.size() + whnf_core_cache_.size() +
                        lparams_cache_.size() + eqv_success_.size() + eqv_failure_.size();
  const size_t kept = ex_.exprs.size() - r.mark.exprs;
  r.next = ex_.exprs.size() + std::max(kRegionMin, kept + caches);
}

}  // namespace cxxlean
