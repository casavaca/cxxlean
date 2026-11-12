// Building and rewriting expressions.
//
// Lean terms use two kinds of variables:
//
//   * A bound variable (BVar) is a de Bruijn index: `bvar i` points at the
//     binder i levels further out. In `fun x => fun y => x`, the body `x` is
//     `bvar 1`. Indices make alpha-equivalent terms identical.
//   * A free variable (FVar) stands for a variable that is in scope but has
//     no binder in the term itself. It has an entry in the local context with
//     its name and type.
//
// The checker never looks inside a binder while its variable is still a
// BVar. To go under `fun x : A => b`, it makes a fresh FVar `x : A` and
// replaces the bvar in `b` with it ("instantiate"). To build a binder again,
// it replaces the FVar with a bvar ("abstract"). This is the "locally
// nameless" representation, the one the official Lean kernel uses.
#pragma once

#include <algorithm>
#include <initializer_list>
#include <stdexcept>
#include <unordered_map>
#include <unordered_set>
#include <utility>
#include <vector>

#include "export.hpp"
#include "intern.hpp"
#include "level.hpp"

namespace cxxlean {

// One variable in scope: what the checker knows about an FVar.
struct Local {
  Idx type = kNone;
  Idx value = kNone;  // set for `let` variables, kNone otherwise
  BinderInfo info = BinderInfo::Default;  // the binder's, for mk_pi / mk_lambda
};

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

class Exprs;

// The arguments of `f a₁ … aₙ`, in order (Exprs::get_app_args). Up to 16 sit
// inside the object, on the caller's stack, so the common case allocates
// nothing; more go to the heap. whnf, def eq and infer ask for the
// arguments of a term millions of times, and a std::vector each time was
// about 5% of Init's time. Not copyable: p_ may point into the object
// itself. Returned by value all the same, as C++17 builds a returned
// temporary in its final place.
class AppArgs {
 public:
  AppArgs(const Exprs& x, Idx e);
  AppArgs(const AppArgs&) = delete;
  AppArgs& operator=(const AppArgs&) = delete;
  size_t size() const { return n_; }
  Idx operator[](size_t i) const { return p_[i]; }
  const Idx* data() const { return p_; }
  const Idx* begin() const { return p_; }
  const Idx* end() const { return p_ + n_; }

 private:
  static constexpr size_t kInline = 16;
  Idx inline_[kInline];
  std::vector<Idx> heap_;
  Idx* p_;
  size_t n_ = 0;
};

// Thrown by Exprs when a declaration makes more terms than it may (see
// Exprs::set_limit); the checker declines the declaration.
struct TooManyTerms : std::runtime_error {
  TooManyTerms() : std::runtime_error("too many terms for one declaration") {}
};

class Exprs {
 public:
  // The checker appends its own nodes to the export's expression table, so
  // that export ids and new nodes live side by side.
  explicit Exprs(Export& ex) : ex_(ex) {}

  // The raw node, for code that treats the fields a and b by position. A
  // copy: making a node may grow the table under a reference.
  ExprNode operator[](Idx e) const { return ex_.exprs[e]; }
  ExprKind kind(Idx e) const { return ex_.exprs[e].kind; }

  // --- reading fields by name ----------------------------------------------
  // The official kernel's names. Each call reads the table afresh and returns
  // a value, so it stays right after new nodes are appended.
  uint32_t bvar_idx(Idx e) const { return ex_.exprs[e].a; }
  Idx fvar_id(Idx e) const { return ex_.exprs[e].a; }  // index into the local context
  Idx sort_level(Idx e) const { return ex_.exprs[e].a; }
  NameIdx const_name(Idx e) const { return NameIdx{ex_.exprs[e].a}; }
  uint32_t const_num_levels(Idx e) const { return ex_.extra[ex_.exprs[e].b]; }
  Idx app_fn(Idx e) const { return ex_.exprs[e].a; }
  Idx app_arg(Idx e) const { return ex_.exprs[e].b; }
  Idx binding_domain(Idx e) const { return ex_.exprs[e].a; }
  Idx binding_body(Idx e) const { return ex_.exprs[e].b; }
  BinderInfo binding_info(Idx e) const { return ex_.exprs[e].bi; }
  Idx mdata_expr(Idx e) const { return ex_.exprs[e].a; }
  // `let x : type := value; body`, with x as bvar 0 in body.
  Idx let_type(Idx e) const { return ex_.exprs[e].a; }
  Idx let_value(Idx e) const { return ex_.extra[ex_.exprs[e].b]; }
  Idx let_body(Idx e) const { return ex_.extra[ex_.exprs[e].b + 1]; }
  // `p.1` of a structure S is Proj with sname = S, idx = 0, expr = p.
  NameIdx proj_sname(Idx e) const { return NameIdx{ex_.extra[ex_.exprs[e].b]}; }
  uint32_t proj_idx(Idx e) const { return ex_.extra[ex_.exprs[e].b + 1]; }
  Idx proj_expr(Idx e) const { return ex_.exprs[e].a; }
  // The text of a StrLit. `strings` stops growing once the file is read, so
  // the reference stays valid.
  const std::string& str_value(Idx e) const {
    const ExprNode& n = ex_.exprs[e];
    if (n.kind != ExprKind::StrLit) throw std::logic_error("str_value of a term that is not a StrLit");
    return ex_.strings[n.a];
  }
  // The digits of a NatLit. A copy: making a literal grows `nat_lits`, which
  // would leave a reference into it dangling.
  std::string nat_digits(Idx e) const {
    const ExprNode& n = ex_.exprs[e];
    if (n.kind != ExprKind::NatLit) throw std::logic_error("nat_digits of a term that is not a NatLit");
    return ex_.nat_lits[n.a];
  }

  // All fields of a Lam or Pi at once (its name is not kept, see ExprNode):
  //   const auto [domain, body, info] = x.binder_of(e);
  struct Binder {
    Idx domain, body;
    BinderInfo info;
  };
  Binder binder_of(Idx e) const {
    const ExprNode& n = ex_.exprs[e];
    return {n.a, n.b, n.bi};
  }

  // `f a b c` is a spine of binary App nodes, `((f a) b) c`. These give the
  // function at its head, `f`, and the arguments in order, `[a, b, c]`.
  Idx get_app_fn(Idx e) const {
    while (kind(e) == ExprKind::App) e = app_fn(e);
    return e;
  }
  AppArgs get_app_args(Idx e) const { return AppArgs(*this, e); }
  // The universe arguments of a Const node: `[0, 1]` for `Prod.{0, 1}`.
  std::vector<Idx> const_levels(Idx e) const {
    const Idx b = ex_.exprs[e].b;
    return {ex_.extra.begin() + b + 1, ex_.extra.begin() + b + 1 + ex_.extra[b]};
  }

  // --- making nodes --------------------------------------------------------
  Idx bvar(uint32_t i);
  Idx fvar(Idx id);
  Idx sort(Idx level);
  Idx constant(NameIdx name, const std::vector<Idx>& levels);
  Idx app(Idx f, Idx arg);
  Idx binder(ExprKind kind, Idx type, Idx body, BinderInfo bi);  // Lam or Pi
  Idx proj(NameIdx sname, uint32_t idx, Idx e);
  Idx let(Idx type, Idx value, Idx body);
  Idx nat_lit(const std::string& digits);  // a Nat literal, in decimal

  // --- the local context ---------------------------------------------------
  // Adds a variable and returns the FVar node that refers to it.
  Idx push_local(Idx type, Idx value = kNone, BinderInfo info = BinderInfo::Default);
  // A copy: push_local may grow the table under a reference.
  Local local(Idx fvar_node) const { return locals_[fvar_id(fvar_node)]; }

  // --- variables -----------------------------------------------------------
  // 1 + the largest index of a bvar that is not bound inside `e`; 0 if `e`
  // has no loose bvars ("closed"). A loose bvar in `fun x => bvar 1` is the
  // `bvar 1`: the lambda binds only bvar 0.
  uint32_t loose_bvar_range(Idx e) const { return ex_.loose_bvar_range(e); }
  bool has_fvar(Idx e) const { return ex_.has_fvar(e); }
  bool has_param(Idx e) const { return ex_.has_param(e); }

  // `body` with its loose `bvar 0` replaced by `value`, and every other loose
  // bvar lowered by one, because one binder above them is gone.
  // `value` must be closed, which it is in the checker: it is an FVar or a
  // term built from FVars.
  Idx instantiate(Idx body, Idx value) { return instantiate_rev(body, 1, &value); }
  // Several at once, the official instantiate_rev(e, n, s): `bvar i` for
  // i < n becomes s[n - 1 - i], and every other loose bvar is lowered by n.
  // s is in the order of the binders, outermost first: for
  // `(fun x y => b) a c`, instantiate_rev(b, 2, [a, c]) puts c in for y
  // (bvar 0) and a for x (bvar 1), in one walk over b instead of two.
  Idx instantiate_rev(Idx body, uint32_t n, const Idx* s);

  // The inverse: `e` with the FVar `fvar_node` replaced by `bvar 0`, ready to
  // become the body of a new binder. `e` must be closed.
  Idx abstract(Idx e, Idx fvar_node) { return abstract(e, 1, &fvar_node); }
  // Several at once, the official abstract(e, n, s): the FVar s[i] becomes
  // `bvar (n - 1 - i)`, ready to go under n binders for s[0] … s[n-1],
  // outermost first. instantiate_rev undoes it.
  Idx abstract(Idx e, uint32_t n, const Idx* fvars);

  // --- building terms from FVars -------------------------------------------
  // `f a₁ … aₙ`.
  Idx mk_app(Idx f, const std::vector<Idx>& args);
  // (x₁ : A₁) → … → body, and fun x₁ … => body, for FVars x₁ … whose types
  // are A₁ …, as the official mk_pi / mk_lambda: abstract the body over
  // all of them at once, then wrap the binders around it from the inside
  // out, each Aᵢ abstracted over the variables before it.
  Idx mk_pi(const std::vector<Idx>& vars, Idx body) { return mk_binding(ExprKind::Pi, vars, body); }
  Idx mk_lambda(const std::vector<Idx>& vars, Idx body) { return mk_binding(ExprKind::Lam, vars, body); }
  // A → B, B not depending on the argument.
  Idx arrow(Idx a, Idx b) { return binder(ExprKind::Pi, a, b, BinderInfo::Default); }

  // The same term, node by node, up to the names and brackets of binders
  // (the official expr_eq_fn). Used to compare what the export declares with
  // what the kernel builds itself: recursors, Quot.
  bool is_equal(Idx a, Idx b, const Levels& lv);
  // A hash of e's content, the same for terms is_equal calls equal: binder
  // names and brackets, and universe levels, left out. Two terms with
  // different hashes are not equal, which makes most failed is_equal calls
  // cheap, as the official kernel's hashes do. 32 bits, as the official
  // ones: it is kept for every node the checker looks at, export nodes
  // included, and an equal hash only means "compare them".
  uint32_t struct_hash(Idx e);

  // --- reclaiming ------------------------------------------------------------
  // The sizes of the tables new terms go into, and dropping everything made
  // after such a mark (TypeChecker::check_decl, after each declaration).
  // truncate leaves the levels to Levels::truncate.
  struct Mark {
    size_t exprs, levels, extra, nat_lits, locals;
  };
  Mark mark() const {
    return {ex_.exprs.size(), ex_.levels.size(), ex_.extra.size(), ex_.nat_lits.size(), locals_.size()};
  }
  void truncate(const Mark& m);
  // Poisoned build: how many dead nodes truncate keeps (see truncate).
  static constexpr size_t kPoisonRoom = size_t{1} << 24;
  // Making a node past this many in the table throws TooManyTerms.
  void set_limit(size_t n) { limit_ = n; }
  // The largest the table has been since the last call (for infer_smoke:
  // what a declaration made, which truncate and compact hide afterwards).
  size_t take_high_water() {
    const size_t h = std::max(high_water_, ex_.exprs.size());
    high_water_ = ex_.exprs.size();
    return h;
  }

  // Where compact put the nodes made after its mark: an older node stays
  // where it is, a kept one has moved down, a dropped one is gone (kNone).
  // Kept nodes keep their order, so this never swaps two nodes.
  // The test build (kPoison) also records where compact really put each
  // kept node, in a std::unordered_map, and checks every answer against it.
  class Relocation {
   public:
    Idx operator()(Idx e) const {
      const Idx to = find(e);
      if constexpr (kPoison) {
        const auto it = ref_.find(e);
        if (to != (e < base_ ? e : it == ref_.end() ? kNone : it->second))
          poison_failed("Relocation differs from where compact put the node");
      }
      return to;
    }
    size_t kept() const { return kept_count_; }

   private:
    friend class Exprs;
    Idx find(Idx e) const {
      if (e < base_) return e;
      const size_t i = e - base_;
      if (i / 64 >= kept_.size()) return kNone;
      const uint64_t bit = uint64_t{1} << (i % 64), w = kept_[i / 64];
      if (!(w & bit)) return kNone;
      return to_ + rank_[i / 64] + static_cast<Idx>(__builtin_popcountll(w & (bit - 1)));
    }
    Idx base_ = 0;
    Idx to_ = 0;  // where the first kept node goes: base_, or the end when poisoned
    size_t kept_count_ = 0;
    std::vector<uint64_t> kept_;  // bit i: node base_ + i is kept
    std::vector<uint32_t> rank_;  // the number of kept nodes before word w
    std::unordered_map<Idx, Idx> ref_;  // the test build's reference: old -> new
  };
  // Of the nodes made after `m`, keeps those the roots reach and drops the
  // rest, the way truncate drops them all; the kept ones move down to fill
  // the gap, and the roots are updated (TypeChecker::collect). Each pair
  // (key, value) of `ephemerons` keeps value as long as key is kept: the
  // caches' entries. False, with nothing changed, when a kept node is a
  // variable made after m: its entry in the local context would have to
  // stay too.
  bool compact(const Mark& m, const std::vector<Idx*>& roots, Relocation& moved,
               const std::vector<std::pair<Idx, Idx>>& ephemerons = {});

  // --- universe parameters -------------------------------------------------
  // `e` with each universe parameter `ps[i]` replaced by `us[i]`, in every
  // Sort and every Const inside it. This is what using `List.{0}` does to the
  // type of `List.{u}`.
  Idx instantiate_lparams(Idx e, const std::vector<NameIdx>& ps, const std::vector<Idx>& us, Levels& lv);

 private:
  // The walks of instantiate, abstract and instantiate_lparams, with what
  // they replace and what they have done so far.
  Idx instantiate_go(Idx e, uint32_t depth);
  Idx abstract_go(Idx e, uint32_t depth);
  Idx instantiate_lparams_go(Idx e);
  const Idx* inst_s_ = nullptr;
  uint32_t inst_n_ = 0;
  uint32_t abs_n_ = 0;
  IdxMap abs_pos_;  // abstract: local id -> its position in the list
  const std::vector<NameIdx>* lp_ps_ = nullptr;
  const std::vector<Idx>* lp_us_ = nullptr;
  bool lp_skip_ = true;  // skip the terms without a parameter (has_param)
  Levels* lp_lv_ = nullptr;
  IdxMap inst_done_, abs_done_, lp_done_;
  size_t limit_ = SIZE_MAX;
  size_t high_water_ = 0;

  Idx push(const ExprNode& n);
  // A node with fields in Export::extra: they go there first, at n.b, and
  // come off again when an earlier node has the same content.
  Idx push_with_extra(ExprNode n, std::initializer_list<Idx> fields);
  // The nodes among a node's fields (Exprs::compact).
  int children(const ExprNode& n, Idx out[3]) const;
  void drop_wide_ranges(size_t from);
  uint64_t node_hash(const ExprNode& n) const;
  bool same_node(const ExprNode& n, Idx other) const;
  Interner interned_;  // the nodes made since the last truncate
  Idx mk_binding(ExprKind kind, const std::vector<Idx>& vars, Idx body);
  // A per-node cache that grows with the expression table.
  template <class T>
  static T& slot(std::vector<T>& v, Idx e, T dflt) {
    if (e >= v.size()) v.resize(e + 1, dflt);
    return v[e];
  }

  Export& ex_;
  std::vector<Local> locals_;
  IdxMap equal_;  // is_equal: pairs found equal
  // Poisoned build: the first mark truncate went back to. Dropped nodes
  // stay dead above it until they take too much room (truncate).
  Mark poison_floor_{SIZE_MAX, 0, 0, 0, 0};
  std::vector<uint32_t> struct_hash_;   // 0 = not computed yet
};

inline AppArgs::AppArgs(const Exprs& x, Idx e) {
  for (Idx f = e; x.kind(f) == ExprKind::App; f = x.app_fn(f)) ++n_;
  if (n_ <= kInline) {
    p_ = inline_;
  } else {
    heap_.resize(n_);
    p_ = heap_.data();
  }
  for (size_t i = n_; i-- > 0; e = x.app_fn(e)) p_[i] = x.app_arg(e);  // from the last one back
}

}  // namespace cxxlean
