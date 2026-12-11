// The data read from a lean4export ndjson file (format 3.1.x).
//
// Names, levels and expressions are stored in flat tables indexed by the ids
// the exporter assigned. The format only promises that an id is defined before
// it is used, so the tables allow holes and out-of-order ids.
#pragma once

#include <cstddef>
#include <cstdint>
#include <gmpxx.h>
#include <string>
#include <string_view>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <vector>

namespace cxxlean {

// Indices into the tables of the export. An expression is an Idx; names and
// declarations have types of their own, so that one cannot be passed for
// another. std::to_underlying gives the number, for the low-level code that
// stores or hashes it.
using Idx = uint32_t;
constexpr Idx kNone = UINT32_MAX;
// A name, such as `Nat.succ`: an index into Export::names.
enum class NameIdx : uint32_t { Anonymous = 0, None = UINT32_MAX };
// A declaration: an index into Export::decls, in file order.
enum class DeclIdx : uint32_t {};

// --- Names -----------------------------------------------------------------

enum class NameKind : uint8_t { Anonymous, Str, Num };

struct NameNode {
  NameKind kind = NameKind::Anonymous;
  NameIdx pre = NameIdx::None;
  uint64_t payload = 0;  // Str: index into the string pool; Num: the number
};

// --- Levels ----------------------------------------------------------------

enum class LevelKind : uint8_t { Zero, Succ, Max, IMax, Param };

struct LevelNode {
  LevelKind kind = LevelKind::Zero;
  Idx a = kNone;  // Succ: argument; Max/IMax: left; Param: the NameIdx
  Idx b = kNone;  // Max/IMax: right
};

// --- Expressions -----------------------------------------------------------

enum class ExprKind : uint8_t { BVar, Sort, Const, App, Lam, Pi, Let, NatLit, StrLit, Proj, MData, FVar };

enum class BinderInfo : uint8_t { Default, Implicit, StrictImplicit, InstImplicit };

struct ExprNode {
  ExprKind kind = ExprKind::BVar;
  BinderInfo bi = BinderInfo::Default;
  // Three facts about the whole term, worked out from the children when
  // the node is made (Export::set_info), as the official kernel keeps them
  // in each node: bit 15 says it has an FVar, bit 14 that it has a universe
  // parameter, and bits 0-13 hold its loose bvar range (see
  // Exprs::loose_bvar_range), or 0x3FFF when the range is too big for
  // them. These 2 bytes were padding before.
  uint16_t info = 0;
  Idx a = kNone, b = kNone;
  // Two fields, 12 bytes in all: what App needs, and App is 85% of
  // Mathlib's nodes. The kinds with more fields keep the rest in
  // Export::extra, from index b on:
  //
  // BVar:   a = de Bruijn index
  // Sort:   a = level
  // Const:  a = name; extra[b] = n, the number of universe arguments,
  //         extra[b+1 .. b+n] = the levels
  // App:    a = function, b = argument
  // Lam/Pi: a = binder type, b = body; bi = the binder's brackets
  // Let:    a = type; extra[b] = value, extra[b+1] = body
  // NatLit: a = index into `nat_lits` (decimal digits)
  // StrLit: a = index into `strings`
  // Proj:   a = structure value; extra[b] = structure name, extra[b+1] = field index
  // MData:  a = the wrapped expression (the metadata itself is dropped)
  // FVar:   a = id in the local context (never in the export; the checker makes them)
  //
  // A binder's name (the x of `fun x => b`) is not kept: it is for people,
  // the kernel never looks at it, as `fun x => x` and `fun y => y` are the
  // same term. Leaving it out lets Lam and Pi fit in two fields, and makes
  // such terms one node.
};
static_assert(sizeof(ExprNode) == 12);

// --- The node tables, and the poisoned test build --------------------------
//
// The checker drops nodes it no longer needs (Exprs::compact, Exprs::truncate)
// and reuses their indices for new ones. That is only right if nothing
// still holds a dropped index: one that does would read whatever node took
// its place, and check the wrong term without any sign of it.
//
// The test build (cmake -DCXXLEAN_POISON=ON) makes such a mistake loud.
// There a dropped node stays in the table, marked dead, and its index is not
// handed out again; every read of the tables goes through NodeTable below,
// which stops the program on a dead node or an index past the end.
#ifdef CXXLEAN_POISON
inline constexpr bool kPoison = true;
#else
inline constexpr bool kPoison = false;
#endif

// A dead node: its kind is none of the real ones.
inline constexpr ExprKind kDeadExpr = static_cast<ExprKind>(0xFF);
inline constexpr LevelKind kDeadLevel = static_cast<LevelKind>(0xFF);
inline bool is_dead(const ExprNode& n) { return n.kind == kDeadExpr; }
inline bool is_dead(const LevelNode& n) { return n.kind == kDeadLevel; }
inline void kill(ExprNode& n) { n = ExprNode{.kind = kDeadExpr}; }
inline void kill(LevelNode& n) { n = LevelNode{.kind = kDeadLevel}; }

[[noreturn]] void poisoned_read(const char* what, size_t i, size_t size);
// The test build's other checks (Exprs::instantiate_rev, …) stop here.
[[noreturn]] void poison_failed(const char* what);

#ifdef CXXLEAN_POISON
template <class T>
class NodeTable : public std::vector<T> {
 public:
  T& operator[](size_t i) { return std::vector<T>::operator[](checked(i)); }
  const T& operator[](size_t i) const { return std::vector<T>::operator[](checked(i)); }
  // The node as it is, dead or not: for the code that drops nodes.
  T& raw(size_t i) { return std::vector<T>::operator[](i); }

 private:
  size_t checked(size_t i) const {
    if (i >= this->size()) poisoned_read("past the end", i, this->size());
    if (is_dead(this->data()[i])) poisoned_read("dead", i, this->size());
    return i;
  }
};
#else
template <class T>
class NodeTable : public std::vector<T> {
 public:
  T& raw(size_t i) { return (*this)[i]; }
};
#endif

// --- Declarations ----------------------------------------------------------

enum class DeclKind : uint8_t { Axiom, Def, Thm, Opaque, Quot, Induct, Ctor, Rec };
enum class Safety : uint8_t { Safe, Unsafe, Partial };
enum class HintKind : uint8_t { Opaque, Abbrev, Regular };
enum class QuotKind : uint8_t { Type, Ctor, Lift, Ind };

// A term of a declaration as the file writes it, not yet checked. It may be
// ill typed, and infer, whnf and def eq assume their terms are well typed:
// on an ill-typed one they may loop or answer wrong. So they get an export
// term in one of two ways: from TypeChecker::check, which checks it, or,
// once its declaration is admitted, from TypeChecker::type_of and value_of.
// `as_written` is for reading it as data: comparing it node by node,
// hashing it, walking it for its shape.
//
// It is an Idx with a different type, so it costs nothing at run time.
class Unchecked {
 public:
  Unchecked() = default;
  explicit Unchecked(Idx e) : e_(e) {}
  Idx as_written() const { return e_; }

 private:
  Idx e_ = kNone;
};
static_assert(sizeof(Unchecked) == sizeof(Idx) && std::is_trivially_copyable_v<Unchecked>);

struct RecRule {
  NameIdx ctor = NameIdx::None;
  uint32_t nfields = 0;
  Unchecked rhs;
};

struct Decl {
  DeclKind kind = DeclKind::Axiom;
  NameIdx name = NameIdx::None;
  std::vector<NameIdx> lparams;
  Unchecked type;
  Unchecked value;  // Def, Thm, Opaque
  Safety safety = Safety::Safe;
  HintKind hint = HintKind::Opaque;
  uint32_t height = 0;    // Regular hints
  QuotKind quot = QuotKind::Type;
  std::vector<NameIdx> all;  // mutual group
  // Induct
  uint32_t num_params = 0, num_indices = 0, num_nested = 0;
  bool is_rec = false, is_reflexive = false;
  std::vector<NameIdx> ctors;
  // Ctor
  NameIdx induct = NameIdx::None;
  uint32_t cidx = 0, num_fields = 0;
  // Rec
  uint32_t num_motives = 0, num_minors = 0;
  bool k = false;
  std::vector<RecRule> rules;
  // Every declaration of one `inductive` line shares the same block id.
  uint32_t block = UINT32_MAX;
};

// An `inductive` line: the indices into `Export::decls` of its parts.
struct InductBlock {
  std::vector<DeclIdx> types, ctors, recs;
};

// --- The whole file --------------------------------------------------------

struct Export {
  std::string lean_version;  // from the meta line, e.g. "4.34.1"

  std::vector<std::string> strings;  // name components and string literals
  // The values of Nat literals. The file writes them in decimal; they are
  // read once into GMP numbers, and arithmetic (literal.cpp) runs on those:
  // converting back and forth costs far more than the arithmetic itself
  // (design.md).
  std::vector<mpz_class> nat_lits;

  std::vector<NameNode> names;    // id 0 is anonymous
  NodeTable<LevelNode> levels;  // indexed by export id; id 0 is zero
  NodeTable<ExprNode> exprs;    // indexed by export id
  std::vector<Idx> extra;         // the fields of Const, Let and Proj nodes that do not fit (ExprNode)

  std::vector<Decl> decls;  // in file order
  std::vector<InductBlock> blocks;
  std::unordered_map<NameIdx, DeclIdx> decl_by_name;

  const NameNode& name(NameIdx n) const { return names[std::to_underlying(n)]; }
  Decl& decl(DeclIdx i) { return decls[std::to_underlying(i)]; }
  const Decl& decl(DeclIdx i) const { return decls[std::to_underlying(i)]; }
  DeclIdx index_of(const Decl& d) const { return DeclIdx{static_cast<uint32_t>(&d - decls.data())}; }
  std::string name_to_string(NameIdx name) const;

  // The facts in ExprNode::info.
  static constexpr uint16_t kHasFVar = 0x8000, kHasParam = 0x4000, kRangeMask = 0x3FFF;
  uint32_t loose_bvar_range(Idx e) const {
    const uint32_t r = exprs[e].info & kRangeMask;
    return r != kRangeMask ? r : wide_ranges.at(e);
  }
  bool has_fvar(Idx e) const { return exprs[e].info & kHasFVar; }
  // Whether a universe parameter (the u of `List.{u}`) occurs in e: if
  // not, setting the parameters leaves e as it is (instantiate_lparams).
  bool has_param(Idx e) const { return exprs[e].info & kHasParam; }
  bool level_has_param(Idx l) const;
  // Fills in the info of node e from its children, which are made before it.
  void set_info(Idx e);
  // The loose bvar ranges info has no room for, by node; a term under
  // 16383 binders would need one. (Lean itself allows up to 2^20.)
  std::unordered_map<Idx, uint32_t> wide_ranges;
};

// The outcome of reading or checking an input, as the arena expects it.
enum class Verdict : int { Accept = 0, Reject = 1, Decline = 2, Error = 3 };

struct ReadResult {
  Verdict verdict = Verdict::Accept;  // Accept means the file was read completely
  std::string message;
  uint64_t line = 0;  // 1-based line of the problem, when there is one
};

// Reads a whole ndjson export from a file descriptor.
ReadResult read_export(int fd, Export& out);

}  // namespace cxxlean
