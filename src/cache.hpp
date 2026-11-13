// The checker's caches: what each one remembers, and how its keys are made.
//
// A term is an Idx, a row of the term table: say #1 is `3` and #0 is `Nat`.
// A cache remembers the answer to a question about terms, so that the
// question is answered once. "What is the type of #1?" is remembered as the
// entry 1 -> 0. Every cache is an IdxMap from a 64-bit key to an Idx; what
// differs is the question, and so what goes into the key. There are three
// kinds (KeyKind):
//
//   Node        The question is about one term: the key is its Idx.
//               infer(#1) = #0 is the entry  0x00000000'00000001 -> 0.
//   NodeAndTag  The question is about a Const node and one part of its
//               declaration, numbered by the tag. For Nat.rec.{1} at #3,
//               "rule 1, with u set to 1" is tag 2, the entry
//               0x00000003'00000002 -> (that term): the node in the high
//               32 bits, the tag in the low ones. The tag is a number, not
//               a node.
//   Pair        The question is about two terms, "is t == s?", in either
//               order: the key holds both, the smaller Idx first, and being
//               in the cache is the answer (the cache is a set).
//
// A cache is named by a CacheId, and its kind is known when the code is
// compiled: so find<CacheId::Whnf>(e) takes one term and
// find<CacheId::LParams>(c, tag) a node and a tag, makes the key itself,
// and any other call does not compile.
//
// Two events change what an Idx stands for, and every cache must follow
// both. check_decl drops the terms a declaration made (decl.cpp): every
// cache is emptied, as the next declaration makes new terms at the same
// Idx. A compaction moves the terms still needed down the table and drops
// the others (collect.cpp): every entry follows its nodes, or goes when one
// is dropped. Both walk all the caches (reset_all, relocate), so a new CacheId
// cannot be left out.
#pragma once

#include <array>
#include <cstdint>
#include <utility>
#include <vector>

#include "expr.hpp"

namespace cxxlean {

enum class CacheId : uint8_t {
  // The type of a term: `3` -> `Nat`. A term always has the same type, free
  // variables too, as an FVar's type never changes after it is made.
  //
  // Check holds the types found by check (infer_only false), which checked
  // the term on the way; InferOnly those found by infer, which did not. So
  // an answer from InferOnly must not tell check that a term is well typed:
  // with P : Prop, infer takes `id P P` and gives P, never looking at the
  // second argument, but check must find that P is not a proof of P.
  //
  // And whether a term checks depends on the declaration being checked:
  // the universe parameters it declares (lparams_), the declarations before
  // it (visible_), and whether it is safe (safety_). Every cache is emptied
  // after a declaration (decl.cpp); check_decl_core empties Check before
  // one too, for a test or a tool that checked terms outside any.
  Check,
  InferOnly,
  // whnf and whnf_core of a term: `(fun x => x) 3` -> `3`. A term always
  // has the same whnf, and the same whnf_core.
  Whnf,
  WhnfCore,
  // lparams_of (whnf.cpp): a part of a declaration with its universe
  // parameters set to the levels of a Const node. `id.{1}`, tag 0: id's
  // value with u set to 1. `Nat.rec.{1}`, tag i + 1: the right side of rule
  // i with u set to 1. The node, not the name, is in the key, because the
  // levels are in the node: Nat.rec.{1} and Nat.rec.{2} give different
  // terms (Sort 1 and Sort 2 in the motive's type).
  LParams,
  // Pairs found equal by is_def_eq, and pairs whose arguments were found
  // not equal in lazy_delta_reduction_step (defeq.cpp).
  EqvSuccess,
  EqvFailure,
  Count,
};

enum class KeyKind : uint8_t { Node, NodeAndTag, Pair };

// The kind of each cache. A CacheId missing here does not compile where its
// kind is asked for (find, insert, ...): the end is not a constant.
constexpr KeyKind key_kind(CacheId id) {
  switch (id) {
    case CacheId::Check:
    case CacheId::InferOnly:
    case CacheId::Whnf:
    case CacheId::WhnfCore: return KeyKind::Node;
    case CacheId::LParams: return KeyKind::NodeAndTag;
    case CacheId::EqvSuccess:
    case CacheId::EqvFailure: return KeyKind::Pair;
    case CacheId::Count: break;
  }
  std::unreachable();
}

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

class Caches {
  template <CacheId id, KeyKind kind>
  static constexpr bool is = key_kind(id) == kind;

 public:
  // Node: a question about the term e.
  template <CacheId id>
    requires is<id, KeyKind::Node>
  const Idx* find(Idx e) const {
    return map<id>().find(e);
  }
  template <CacheId id>
    requires is<id, KeyKind::Node>
  void insert(Idx e, Idx answer) {
    map<id>().insert(e, answer);
  }

  // NodeAndTag: a question about the Const node c and its part `tag`.
  template <CacheId id>
    requires is<id, KeyKind::NodeAndTag>
  const Idx* find(Idx c, uint32_t tag) const {
    return map<id>().find(tagged_key(c, tag));
  }
  template <CacheId id>
    requires is<id, KeyKind::NodeAndTag>
  void insert(Idx c, uint32_t tag, Idx answer) {
    map<id>().insert(tagged_key(c, tag), answer);
  }

  // Pair: a set of pairs {t, s}.
  template <CacheId id>
    requires is<id, KeyKind::Pair>
  bool contains(Idx t, Idx s) const {
    return map<id>().contains(pair_key(t, s));
  }
  template <CacheId id>
    requires is<id, KeyKind::Pair>
  void add(Idx t, Idx s) {
    map<id>().insert(pair_key(t, s), 0);
  }

  // infer_type_core's cache, picked by its bool: InferOnly for infer, Check
  // for check. The two are next to each other, so this is one index, as it
  // is on a hot path.
  const Idx* find_type(Idx e, bool infer_only) const { return type_map(infer_only).find(e); }
  void insert_type(Idx e, bool infer_only, Idx type) { type_map(infer_only).insert(e, type); }

  template <CacheId id>
  void reset() {
    map<id>().reset();
  }
  void reset_all() {
    for (IdxMap& m : maps_) m.reset();
  }
  // The test build: caches that remember nothing (IdxMap::switch_off).
  void switch_off_all() {
    for (IdxMap& m : maps_) m.switch_off();
  }

  // For compaction (collect.cpp), which moves the terms still needed down
  // the table and drops the others. Each cache takes its keys apart by its
  // kind, known when compiling (for_each_id).

  // f(node, answer) for every entry with an answer: the node its key names,
  // and the answer (a Pair cache has none). Compaction keeps the answer
  // while the node lives (the entry is an ephemeron).
  template <class F>
  void each_answer(F f) const {
    for_each_id([&]<CacheId id>() {
      if constexpr (key_kind(id) == KeyKind::Node)
        map<id>().for_each([&](uint64_t key, Idx answer) { f(static_cast<Idx>(key), answer); });
      else if constexpr (key_kind(id) == KeyKind::NodeAndTag)
        map<id>().for_each([&](uint64_t key, Idx answer) { f(tagged_node(key), answer); });
    });
  }

  // Moves every entry with its nodes: moved(e) is where e is now, or kNone
  // if it was dropped, and then the entry goes too. A tag is a number and
  // stays as it is; a pair is put in order again.
  void relocate(const Exprs::Relocation& moved) {
    for_each_id([&]<CacheId id>() {
      IdxMap& m = map<id>();
      std::vector<std::pair<uint64_t, Idx>> kept;
      kept.reserve(m.size());
      m.for_each([&](uint64_t key, Idx answer) {
        if constexpr (key_kind(id) == KeyKind::Node) {
          const Idx e = moved(static_cast<Idx>(key)), a = moved(answer);
          if (e != kNone && a != kNone) kept.push_back({e, a});
        } else if constexpr (key_kind(id) == KeyKind::NodeAndTag) {
          const Idx c = moved(tagged_node(key)), a = moved(answer);
          if (c != kNone && a != kNone) kept.push_back({tagged_key(c, tagged_tag(key)), a});
        } else {
          const auto [t, s] = pair_nodes(key);
          const Idx t2 = moved(t), s2 = moved(s);
          if (t2 != kNone && s2 != kNone) kept.push_back({pair_key(t2, s2), 0});
        }
      });
      m.reset();
      for (const auto& [key, answer] : kept) m.insert(key, answer);
    });
  }

  // f(node) for every node a cache names, in a key or an answer: the test
  // build reads each one after a compaction, to check it is alive.
  template <class F>
  void each_node(F f) const {
    for_each_id([&]<CacheId id>() {
      map<id>().for_each([&](uint64_t key, Idx answer) {
        if constexpr (key_kind(id) == KeyKind::Node) {
          f(static_cast<Idx>(key)), f(answer);
        } else if constexpr (key_kind(id) == KeyKind::NodeAndTag) {
          f(tagged_node(key)), f(answer);
        } else {
          const auto [t, s] = pair_nodes(key);
          f(t), f(s);
        }
      });
    });
  }

  // The number of entries in all caches.
  size_t size() const {
    size_t n = 0;
    for (const IdxMap& m : maps_) n += m.size();
    return n;
  }

 private:
  // Calls f.operator()<id>() once for every CacheId, written out by the
  // compiler: inside f, id is a constant, so `if constexpr` on key_kind(id)
  // keeps only the code for that cache's kind.
  template <class F>
  static void for_each_id(F f) {
    [&]<size_t... i>(std::index_sequence<i...>) {
      (f.template operator()<static_cast<CacheId>(i)>(), ...);
    }(std::make_index_sequence<std::to_underlying(CacheId::Count)>{});
  }

  static_assert(std::to_underlying(CacheId::InferOnly) == std::to_underlying(CacheId::Check) + 1);
  static_assert(key_kind(CacheId::Check) == KeyKind::Node && key_kind(CacheId::InferOnly) == KeyKind::Node);
  IdxMap& type_map(bool infer_only) { return maps_[std::to_underlying(CacheId::Check) + infer_only]; }
  const IdxMap& type_map(bool infer_only) const { return maps_[std::to_underlying(CacheId::Check) + infer_only]; }
  template <CacheId id>
  IdxMap& map() {
    return maps_[std::to_underlying(id)];
  }
  template <CacheId id>
  const IdxMap& map() const {
    return maps_[std::to_underlying(id)];
  }
  std::array<IdxMap, std::to_underlying(CacheId::Count)> maps_;
};

}  // namespace cxxlean
