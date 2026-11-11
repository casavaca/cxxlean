// Hash-consing: making a node whose content an earlier made node already
// has returns that earlier node instead of a copy. So every cache keyed by
// Idx (whnf, def eq, infer) finds a term however many times it is rebuilt,
// and memory holds each made term once. A made node can still have the
// content of one of the export's own nodes, which never enter the index
// (below): equal content is then two Idx, and def eq finds them equal by
// comparing them.
//
// Interner is the index behind it: from a node's hash to the nodes with that
// hash, so that Exprs::push and Levels::push can ask "made before?". It
// holds only the nodes made since its last reset: the checker resets it
// when it drops a declaration's terms (TypeChecker::check_decl), and the
// export's own nodes, which the exporter already made unique, never enter
// it.
//
// Open addressing: a node sits in the first free slot from its home, the
// slot its hash picks. A slot is 8 bytes, the node's Idx and the low 32
// bits of its hash. 32 bits are enough to find the home in any table this
// size can reach (at most 2^32 slots), so growing the table needs no
// hashing again; the rest of the hash is not needed, as same() decides.
// (This index is the largest table a big declaration makes: 16-byte slots
// with a generation each, as before, took about 3 GB at arena's app-lam.)
//
// The test build (kPoison) keeps a second index beside it, a plain
// std::unordered_multimap, and checks every answer against it.
#pragma once

#include <algorithm>
#include <bit>
#include <cstdint>
#include <unordered_map>
#include <vector>

#include "export.hpp"

namespace cxxlean {

class Interner {
 public:
  // Forgets every node. The table starts again at the size the last
  // declaration needed: the next one is often alike, and then it does not
  // grow the table step by step again (each step moves every node). Clearing
  // costs no more than the nodes the last declaration put in, and one huge
  // declaration does not leave a huge table to clear after every small one.
  void reset() {
    const size_t want = std::max(kInitial, std::bit_ceil(2 * peak_));
    if (slots_.size() != want) std::vector<Slot>().swap(slots_);
    slots_.assign(want, Slot{0, kNone});
    count_ = 0;
    peak_ = 0;
    if constexpr (kPoison) ref_.clear();
  }

  // An earlier node with hash `h` for which `same(idx)` holds, or kNone.
  template <class Same>
  Idx find(uint64_t h, Same same) const {
    const Idx found = find_core(h, same);
    if constexpr (kPoison) {
      Idx expected = kNone;
      for (auto [it, last] = ref_.equal_range(h); it != last; ++it)
        if (same(it->second)) expected = it->second;
      if (found != expected) poison_failed("Interner::find differs from the reference");
    }
    return found;
  }

  // Records node `idx`, with hash `h`; find said there was none like it.
  void insert(uint64_t h, Idx idx) {
    if (2 * (count_ + 1) > slots_.size()) grow();  // at most half full
    place(static_cast<uint32_t>(h), idx);
    peak_ = std::max(peak_, count_);
    if constexpr (kPoison) ref_.emplace(h, idx);
  }

  // Takes node `idx`, with hash `h`, out (Exprs::compact). Emptying its slot
  // alone could cut a later node off from its own home slot, so the nodes
  // after it in the run move back to fill the hole when they may (Knuth's
  // Algorithm R for deletion with linear probing).
  void erase(uint64_t h, Idx idx) {
    if constexpr (kPoison) {
      auto [it, last] = ref_.equal_range(h);
      while (it != last && it->second != idx) ++it;
      if (it == last) poison_failed("Interner::erase of a node the reference does not hold");
      ref_.erase(it);
    }
    erase_core(h, idx);
    if (kPoison && count_ != ref_.size()) poison_failed("Interner::erase: the count differs from the reference");
  }

 private:
  template <class Same>
  Idx find_core(uint64_t h, Same same) const {
    if (slots_.empty()) return kNone;
    const uint32_t lo = static_cast<uint32_t>(h);
    for (size_t i = lo & mask();; i = (i + 1) & mask()) {
      const Slot& s = slots_[i];
      if (s.idx == kNone) return kNone;
      if (s.lo == lo && same(s.idx)) return s.idx;
    }
  }

  void erase_core(uint64_t h, Idx idx) {
    size_t hole = static_cast<uint32_t>(h) & mask();
    while (slots_[hole].idx != idx) {
      if (kPoison && slots_[hole].idx == kNone) poison_failed("Interner::erase: the node is not in the table");
      hole = (hole + 1) & mask();
    }
    for (size_t j = (hole + 1) & mask(); slots_[j].idx != kNone; j = (j + 1) & mask()) {
      // The node at j may move to the hole if its home is not after the
      // hole on the way to j (cyclically): it then still finds it.
      const size_t home = slots_[j].lo & mask();
      if (((j - home) & mask()) >= ((j - hole) & mask())) {
        slots_[hole] = slots_[j];
        hole = j;
      }
    }
    slots_[hole].idx = kNone;
    --count_;
  }

  struct Slot {
    uint32_t lo;  // the low 32 bits of the node's hash
    Idx idx;      // kNone: the slot is empty
  };
  static constexpr size_t kInitial = 1024;
  size_t mask() const { return slots_.size() - 1; }
  void place(uint32_t lo, Idx idx) {
    size_t i = lo & mask();
    while (slots_[i].idx != kNone) i = (i + 1) & mask();
    slots_[i] = {lo, idx};
    ++count_;
  }
  void grow() {
    std::vector<Slot> old;
    old.swap(slots_);
    slots_.assign(old.empty() ? kInitial : 2 * old.size(), Slot{0, kNone});
    count_ = 0;
    for (const Slot& s : old)
      if (s.idx != kNone) place(s.lo, s.idx);
  }
  std::vector<Slot> slots_;
  size_t count_ = 0;
  size_t peak_ = 0;  // the most nodes held since the last reset
  std::unordered_multimap<uint64_t, Idx> ref_;  // the test build's reference
};

// The finalizer of SplitMix64: every bit of x affects every bit of the
// result, the low ones included, which the tables index by.
inline uint64_t fmix64(uint64_t x) {
  x ^= x >> 30;
  x *= 0xBF58476D1CE4E5B9ull;
  x ^= x >> 27;
  x *= 0x94D049BB133111EBull;
  return x ^ (x >> 31);
}

// A hash of three 64-bit words at once, for the hot path of hash-consing
// (Exprs::node_hash): the three products do not wait for each other, and
// only one finalizer follows. mix below does one word at a time.
inline uint64_t hash3(uint64_t x, uint64_t y, uint64_t z) {
  return fmix64(x * 0x9E3779B97F4A7C15ull + y * 0xC2B2AE3D27D4EB4Full + z * 0x165667B19E3779F9ull);
}

// Mixing a few 64-bit words into one hash (the finalizer of SplitMix64).
inline uint64_t mix(uint64_t h, uint64_t v) {
  h ^= v + 0x9E3779B97F4A7C15ull + (h << 6) + (h >> 2);
  h ^= h >> 30;
  h *= 0xBF58476D1CE4E5B9ull;
  h ^= h >> 27;
  h *= 0x94D049BB133111EBull;
  return h ^ (h >> 31);
}

}  // namespace cxxlean
