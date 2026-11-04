// The data read from a lean4export ndjson file (format 3.1.x).
//
// Names, levels and expressions are stored in flat tables indexed by the ids
// the exporter assigned. The format only promises that an id is defined before
// it is used, so the tables allow holes and out-of-order ids.
#pragma once

#include <cstdint>
#include <string>
#include <string_view>
#include <unordered_map>
#include <vector>

namespace cxxlean {

using Idx = uint32_t;
constexpr Idx kNone = UINT32_MAX;

// --- Names -----------------------------------------------------------------

enum class NameKind : uint8_t { Anonymous, Str, Num };

struct NameNode {
  NameKind kind = NameKind::Anonymous;
  Idx pre = kNone;       // canonical id of the prefix
  uint64_t payload = 0;  // Str: index into the string pool; Num: the number
};

// --- Levels ----------------------------------------------------------------

enum class LevelKind : uint8_t { Zero, Succ, Max, IMax, Param };

struct LevelNode {
  LevelKind kind = LevelKind::Zero;
  Idx a = kNone;  // Succ: argument; Max/IMax: left; Param: canonical name id
  Idx b = kNone;  // Max/IMax: right
};

// --- Expressions -----------------------------------------------------------

enum class ExprKind : uint8_t { BVar, Sort, Const, App, Lam, Pi, Let, NatLit, StrLit, Proj, MData, FVar };

enum class BinderInfo : uint8_t { Default, Implicit, StrictImplicit, InstImplicit };

struct ExprNode {
  ExprKind kind = ExprKind::BVar;
  BinderInfo bi = BinderInfo::Default;
  Idx a = kNone, b = kNone, c = kNone, d = kNone;
  // BVar:   a = de Bruijn index
  // Sort:   a = level
  // Const:  a = name, b = first level in `level_lists`, c = number of levels
  // App:    a = function, b = argument
  // Lam/Pi: a = binder name, b = binder type, c = body
  // Let:    a = name, b = type, c = value, d = body
  // NatLit: a = index into `nat_lits` (decimal digits)
  // StrLit: a = index into `strings`
  // Proj:   a = structure name, b = field index, c = structure value
  // MData:  a = the wrapped expression (the metadata itself is dropped)
  // FVar:   a = id in the local context (never in the export; the checker makes them)
};

// --- Declarations ----------------------------------------------------------

enum class DeclKind : uint8_t { Axiom, Def, Thm, Opaque, Quot, Induct, Ctor, Rec };
enum class Safety : uint8_t { Safe, Unsafe, Partial };
enum class HintKind : uint8_t { Opaque, Abbrev, Regular };
enum class QuotKind : uint8_t { Type, Ctor, Lift, Ind };

struct RecRule {
  Idx ctor = kNone;  // canonical name id
  uint32_t nfields = 0;
  Idx rhs = kNone;
};

struct Decl {
  DeclKind kind = DeclKind::Axiom;
  Idx name = kNone;          // canonical name id
  std::vector<Idx> lparams;  // canonical name ids
  Idx type = kNone;
  Idx value = kNone;  // Def, Thm, Opaque
  Safety safety = Safety::Safe;
  HintKind hint = HintKind::Opaque;
  uint32_t height = 0;    // Regular hints
  QuotKind quot = QuotKind::Type;
  std::vector<Idx> all;   // mutual group (canonical name ids)
  // Induct
  uint32_t num_params = 0, num_indices = 0, num_nested = 0;
  bool is_rec = false, is_reflexive = false;
  std::vector<Idx> ctors;
  // Ctor
  Idx induct = kNone;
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
  std::vector<uint32_t> types, ctors, recs;
};

// --- The whole file --------------------------------------------------------

struct Export {
  std::string lean_version;  // from the meta line, e.g. "4.34.1"

  std::vector<std::string> strings;   // name components and string literals
  std::vector<std::string> nat_lits;  // decimal digits of Nat literals

  std::vector<NameNode> names;    // canonical names; id 0 is anonymous
  std::vector<LevelNode> levels;  // indexed by export id; id 0 is zero
  std::vector<ExprNode> exprs;    // indexed by export id
  std::vector<Idx> level_lists;   // universe arguments of Const nodes

  std::vector<Decl> decls;  // in file order
  std::vector<InductBlock> blocks;
  std::unordered_map<Idx, uint32_t> decl_by_name;  // canonical name id -> decls index

  std::string name_to_string(Idx name) const;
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
