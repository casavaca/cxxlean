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
// The caches point at terms too. A key does not keep itself alive: an
// entry whose key is dropped is dropped with it, as nobody can ask that
// question again. But a key that is kept keeps its value (the pair is an
// "ephemeron"), as the question may come again. Without that, a value that
// only the cache held was dropped while its key lived on, and computed
// afresh every time: arena's reachability, a breadth-first search run by
// `decide`, took 28 minutes instead of 14 seconds. The kept entries follow
// their terms down. (The official kernel's caches keep every key alive as
// well, which is why it needs 4 GB on arena's magma-list-pair-n21.)
//
// When. Compacting walks what is kept and the caches, so it is worth doing
// only when much more has been made since: at first after kRegionMin new
// terms, then whenever the region has grown by what the last compaction
// kept plus the size of the caches. Each made term then pays a constant
// share of the work, and small computations never collect at all.
#include "typecheck.hpp"

#include <algorithm>
#include <optional>
#include <utility>

namespace cxxlean {

namespace {

// Keeps the entries of a cache whose nodes are kept, moved with them.
// `nodes(key, value)` gives the key and the value with their nodes
// relocated, or nullopt when one of them is dropped.
template <class F>
void relocate(IdxMap& cache, F nodes) {
  std::vector<std::pair<uint64_t, Idx>> kept;
  kept.reserve(cache.size());
  cache.for_each([&](uint64_t k, Idx v) {
    if (auto kv = nodes(k, v)) kept.push_back(*kv);
  });
  cache.reset();
  for (const auto& [k, v] : kept) cache.insert(k, v);
}

}  // namespace

void TypeChecker::collect_core(Region& r, std::initializer_list<Idx*> roots) {
  // The caches' entries, as (key, value): a value stays while its key does.
  std::vector<std::pair<Idx, Idx>> entries;
  for (const IdxMap* c : {&infer_cache_[0], &infer_cache_[1], &whnf_cache_, &whnf_core_cache_})
    c->for_each([&](uint64_t k, Idx v) {
      if (v >= r.mark.exprs) entries.push_back({static_cast<Idx>(k), v});
    });
  lparams_cache_.for_each([&](uint64_t k, Idx v) {
    if (v >= r.mark.exprs) entries.push_back({static_cast<Idx>(k >> 32), v});
  });
  Exprs::Relocation moved;
  if (!x_.compact(r.mark, std::vector<Idx*>(roots), moved, entries)) {
    r.next = ex_.exprs.size() + kRegionMin;  // a new variable is in use: try again later
    return;
  }
  using KV = std::optional<std::pair<uint64_t, Idx>>;
  // A node and its value: infer, whnf and whnf_core.
  auto node_to_node = [&](uint64_t k, Idx v) -> KV {
    const Idx k2 = moved(static_cast<Idx>(k)), v2 = moved(v);
    if (k2 == kNone || v2 == kNone) return std::nullopt;
    return std::pair{uint64_t{k2}, v2};
  };
  // A node and 32 more bits (lparams_of in whnf.cpp), to a node.
  auto keyed = [&](uint64_t k, Idx v) -> KV {
    const Idx c = moved(static_cast<Idx>(k >> 32)), v2 = moved(v);
    if (c == kNone || v2 == kNone) return std::nullopt;
    return std::pair{(uint64_t{c} << 32) | (k & 0xFFFFFFFFu), v2};
  };
  // A pair of nodes (pair_key in defeq.cpp). Kept nodes keep their order,
  // so the smaller one stays the smaller one.
  auto pair = [&](uint64_t k, Idx v) -> KV {
    const Idx a = moved(static_cast<Idx>(k >> 32)), b = moved(static_cast<Idx>(k));
    if (a == kNone || b == kNone) return std::nullopt;
    return std::pair{(uint64_t{a} << 32) | b, v};
  };
  relocate(infer_cache_[0], node_to_node);
  relocate(infer_cache_[1], node_to_node);
  relocate(whnf_cache_, node_to_node);
  relocate(whnf_core_cache_, node_to_node);
  relocate(lparams_cache_, keyed);
  relocate(eqv_success_, pair);
  relocate(eqv_failure_, pair);
  const size_t caches = infer_cache_[0].size() + infer_cache_[1].size() + whnf_cache_.size() + whnf_core_cache_.size() +
                        lparams_cache_.size() + eqv_success_.size() + eqv_failure_.size();
  const size_t kept = moved.kept();
  r.next = ex_.exprs.size() + std::max(kRegionMin, kept + caches);
}

}  // namespace cxxlean
