#pragma once

#include <cstddef>
#include <cstdint>
#include <utility>
#include <unordered_map>
#include <vector>

#include "export.hpp"

namespace cxxlean {

// A map from 64-bit keys to Idx, for the checker's caches and for the
// memo of one walk over a term (instantiate, …). Emptying it only bumps a
// generation number: entries of older generations count as empty. So the
// table is reused, and nothing is allocated or freed per entry or per
// reset (std::unordered_map allocates every entry, and its clear frees
// them one by one and clears all its buckets: some 20% of Init's time).
// Open addressing: a key lives in the first free slot from its hash on.
// The test build (kPoison) keeps a std::unordered_map beside it and checks
// every answer against that.
class IdxMap {
 public:
  void reset() {
    if (++gen_ == 0) {  // wrapped around: really empty the table once
      for (Slot& s : slots_) s.gen = 0;
      gen_ = 1;
    }
    count_ = 0;
    if constexpr (kPoison) ref_.clear();
  }
  const Idx* find(uint64_t key) const {
    if (kPoison && off_) return nullptr;
    const Idx* found = find_core(key);
    if constexpr (kPoison) {
      const auto it = ref_.find(key);
      if (it == ref_.end() ? found != nullptr : found == nullptr || *found != it->second)
        poison_failed("IdxMap::find differs from the reference");
    }
    return found;
  }
  bool contains(uint64_t key) const { return find(key) != nullptr; }
  void insert(uint64_t key, Idx value) {
    if (kPoison && off_) return;
    insert_core(key, value);
    if constexpr (kPoison) {
      ref_[key] = value;
      if (count_ != ref_.size()) poison_failed("IdxMap::insert: the count differs from the reference");
    }
  }
  size_t size() const { return count_; }
  // Poisoned build (export.hpp): a cache that remembers nothing, to check
  // that the caches change no verdict (TypeChecker, CXXLEAN_NO_CACHE).
  void switch_off() { off_ = true; }
  // Calls f(key, value) for every entry.
  template <class F>
  void for_each(F f) const {
    size_t n = 0;
    for (const Slot& s : slots_)
      if (s.gen == gen_) {
        if constexpr (kPoison) {
          const auto it = ref_.find(s.key);
          if (it == ref_.end() || it->second != s.value) poison_failed("IdxMap::for_each: an entry the reference does not hold");
          ++n;
        }
        f(s.key, s.value);
      }
    if (kPoison && n != ref_.size()) poison_failed("IdxMap::for_each: an entry of the reference is missing");
  }

 private:
  const Idx* find_core(uint64_t key) const {
    if (slots_.empty()) return nullptr;
    for (size_t i = hash(key);; i = (i + 1) & (slots_.size() - 1)) {
      const Slot& s = slots_[i];
      if (s.gen != gen_) return nullptr;
      if (s.key == key) return &s.value;
    }
  }
  void insert_core(uint64_t key, Idx value) {
    if (2 * (count_ + 1) > slots_.size()) grow();
    for (size_t i = hash(key);; i = (i + 1) & (slots_.size() - 1)) {
      Slot& s = slots_[i];
      if (s.gen != gen_) {
        s = {key, value, gen_};
        ++count_;
        return;
      }
      if (s.key == key) {
        s.value = value;
        return;
      }
    }
  }
  struct Slot {
    uint64_t key;
    Idx value;
    uint32_t gen;
  };
  size_t hash(uint64_t key) const { return (key * 0x9E3779B97F4A7C15ull) >> (64 - bits_); }
  void grow() {
    std::vector<Slot> old;
    old.swap(slots_);
    bits_ = old.empty() ? 6 : bits_ + 1;
    slots_.assign(size_t{1} << bits_, Slot{0, 0, 0});
    const uint32_t g = gen_;
    gen_ = 1;
    count_ = 0;
    for (const Slot& s : old)
      if (s.gen == g) insert_core(s.key, s.value);
  }
  std::vector<Slot> slots_;
  uint32_t gen_ = 1;
  unsigned bits_ = 0;
  size_t count_ = 0;
  bool off_ = false;
  std::unordered_map<uint64_t, Idx> ref_;  // the test build's reference
};

// Keys made of two 32-bit numbers (cache.hpp).
// A NodeAndTag key: the node in the high 32 bits, the tag in the low ones.
inline uint64_t tagged_key(Idx node, uint32_t tag) { return (uint64_t{node} << 32) | tag; }
inline Idx tagged_node(uint64_t key) { return static_cast<Idx>(key >> 32); }
inline uint32_t tagged_tag(uint64_t key) { return static_cast<uint32_t>(key); }

// A Pair key, for the pair in either order: the smaller node in the high 32
// bits. pair_key(9, 8) == pair_key(8, 9) == 0x00000008'00000009.
inline uint64_t pair_key(Idx t, Idx s) {
  if (t > s) std::swap(t, s);
  return (uint64_t{t} << 32) | s;
}
inline std::pair<Idx, Idx> pair_nodes(uint64_t key) {
  return {static_cast<Idx>(key >> 32), static_cast<Idx>(key)};
}

}  // namespace cxxlean
