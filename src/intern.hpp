// Hash-consing: making a node whose content an earlier node already has
// returns that earlier node instead of a copy. Then equal content means
// equal Idx, so every cache keyed by Idx (whnf, def eq, infer) finds a term
// however many times it is rebuilt, and memory holds each term once.
//
// Interner is the index behind it: from a node's hash to the nodes with that
// hash, so that Exprs::push and Levels::push can ask "made before?". It
// holds only the nodes made since its last reset: the checker resets it
// when it drops a declaration's terms (TypeChecker::check_decl), and the
// export's own nodes, which the exporter already made unique, never enter
// it. Open addressing with generations, like ScratchMap (expr.hpp).
#pragma once

#include <cstdint>
#include <vector>

#include "export.hpp"

namespace cxxlean {

class Interner {
 public:

  void reset() {
    if (++gen_ == 0) {  // wrapped around: really empty the table once
      for (Slot& s : slots_) s.gen = 0;
      gen_ = 1;
    }
    count_ = 0;
  }

  // An earlier node with hash `h` for which `same(idx)` holds, or kNone.
  template <class Same>
  Idx find(uint64_t h, Same same) const {
    if (slots_.empty()) return kNone;
    for (size_t i = h & (slots_.size() - 1);; i = (i + 1) & (slots_.size() - 1)) {
      const Slot& s = slots_[i];
      if (s.gen != gen_) return kNone;
      if (s.hash == h && same(s.idx)) return s.idx;
    }
  }

  // Records node `idx`, with hash `h`; find said there was none like it.
  void insert(uint64_t h, Idx idx) {
    if (2 * (count_ + 1) > slots_.size()) grow();  // at most half full
    place(h, idx);
  }

  // Takes node `idx`, with hash `h`, out (Exprs::compact). Emptying its slot
  // alone could cut a later node off from its own home slot, so the nodes
  // after it in the run move back to fill the hole when they may (Knuth's
  // Algorithm R for deletion with linear probing).
  void erase(uint64_t h, Idx idx) {
    const size_t mask = slots_.size() - 1;
    size_t hole = h & mask;
    while (!(slots_[hole].gen == gen_ && slots_[hole].idx == idx)) hole = (hole + 1) & mask;
    for (size_t j = (hole + 1) & mask; slots_[j].gen == gen_; j = (j + 1) & mask) {
      // The node at j may move to the hole if its home is not after the
      // hole on the way to j (cyclically): it then still finds it.
      const size_t home = slots_[j].hash & mask;
      if (((j - home) & mask) >= ((j - hole) & mask)) {
        slots_[hole] = slots_[j];
        hole = j;
      }
    }
    slots_[hole].gen = 0;  // gen_ is never 0: the slot is empty
    --count_;
  }

 private:
  struct Slot {
    uint64_t hash;
    Idx idx;
    uint32_t gen;
  };
  void place(uint64_t h, Idx idx) {
    size_t i = h & (slots_.size() - 1);
    while (slots_[i].gen == gen_) i = (i + 1) & (slots_.size() - 1);
    slots_[i] = {h, idx, gen_};
    ++count_;
  }
  void grow();
  std::vector<Slot> slots_;
  uint32_t gen_ = 1;
  size_t count_ = 0;
};

inline void Interner::grow() {
  std::vector<Slot> old;
  old.swap(slots_);
  slots_.assign(old.empty() ? 1024 : 2 * old.size(), Slot{0, 0, 0});
  const uint32_t g = gen_;
  gen_ = 1;
  count_ = 0;
  for (const Slot& s : old)
    if (s.gen == g) place(s.hash, s.idx);
}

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
