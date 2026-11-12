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
#include <utility>

namespace cxxlean {

void TypeChecker::collect_core(Region& r, std::initializer_list<Idx*> roots) {
  // The caches' entries, as (key node, answer): an answer stays while its
  // key does. Only answers made in the region matter here.
  std::vector<std::pair<Idx, Idx>> entries;
  caches_.each_answer([&](Idx node, Idx answer) {
    if (answer >= r.mark.exprs) entries.push_back({node, answer});
  });
  Exprs::Relocation moved;
  if (!x_.compact(r.mark, std::vector<Idx*>(roots), moved, entries)) {
    r.next = ex_.exprs.size() + kRegionMin;  // a new variable is in use: try again later
    return;
  }
  caches_.relocate(moved);
  // The test build: every node a cache names is alive. Reading a dead or
  // dropped node stops the program (NodeTable).
  if constexpr (kPoison) caches_.each_node([&](Idx e) { (void)ex_.exprs[e]; });
  r.next = ex_.exprs.size() + std::max(kRegionMin, moved.kept() + caches_.size());
}

}  // namespace cxxlean
