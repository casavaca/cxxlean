// Fingerprints of declarations: a SHA-256 hash that changes when anything the
// declaration means changes, including anything it uses. literal.cpp trusts
// GMP with Nat.add, Nat.div, … only when their fingerprints are those of
// Lean's own definitions (nat_fingerprints.inc).
//
// Why "anything it uses": Nat.div calls Nat.div.go, which calls Nat.sub, …;
// a forged Nat.div.go makes the real-looking Nat.div compute something else.
// So a declaration's fingerprint covers what it refers to, the way a git
// commit hash covers its whole history (a Merkle hash):
//
//   fingerprint(declaration) = SHA-256(its name, universe parameters, type,
//                                      value, with each constant it uses
//                                      replaced by that constant's
//                                      fingerprint)
//
// A term's hash is built node by node from the hashes of its children.
// Binder names and brackets are left out: they mean nothing to the kernel.
// A theorem's proof is left out too: any proof of the same statement
// computes the same (proof irrelevance), and the kernel checks the proof
// anyway. An opaque's value never unfolds, so it is left out as well.
//
// An inductive type refers to itself (Nat.succ : Nat → Nat), so it has no
// "earlier" fingerprint to use. The whole block is hashed at once, with
// references to its own members written as their position in the block;
// each member's fingerprint is then the block's and its position.
//
// A fingerprint that does not match only means: no GMP, compute by
// unfolding. It never makes the kernel accept or reject anything.
#include "typecheck.hpp"

namespace cxxlean {

// The bytes a hash is taken of. Every field is written with its length or a
// fixed width, so two different inputs never give the same bytes.
struct Hasher {
  std::string buf;
  Hasher& tag(const char* t) {
    buf += t;
    buf += '\0';
    return *this;
  }
  Hasher& num(uint64_t v) {
    for (int i = 0; i < 8; ++i) buf += static_cast<char>(v >> (8 * i));
    return *this;
  }
  Hasher& str(const std::string& s) {
    num(s.size());
    buf += s;
    return *this;
  }
  Hasher& hash(const Hash& h) {
    buf.append(reinterpret_cast<const char*>(h.data()), h.size());
    return *this;
  }
  Hash done() const { return sha256(buf); }
};

namespace {
constexpr uint32_t kNoBlock = UINT32_MAX;
}  // namespace

// Position of declaration d in its block: types, then constructors, then
// recursors.
uint32_t TypeChecker::member_index(DeclIdx d) const {
  const InductBlock& b = ex_.blocks[ex_.decl(d).block];
  uint32_t k = 0;
  for (const auto* part : {&b.types, &b.ctors, &b.recs})
    for (DeclIdx m : *part) {
      if (m == d) return k;
      ++k;
    }
  return UINT32_MAX;
}

Hash TypeChecker::level_fp(Idx l) {
  if (auto it = level_fp_.find(l); it != level_fp_.end()) return it->second;
  ensure_lasting(l, decl_start_.levels, "level");
  const LevelNode& n = ex_.levels[l];
  Hasher h;
  switch (n.kind) {
    case LevelKind::Zero: h.tag("zero"); break;
    case LevelKind::Succ: h.tag("succ").hash(level_fp(n.a)); break;
    case LevelKind::Max: h.tag("max").hash(level_fp(n.a)).hash(level_fp(n.b)); break;
    case LevelKind::IMax: h.tag("imax").hash(level_fp(n.a)).hash(level_fp(n.b)); break;
    case LevelKind::Param: h.tag("param").str(ex_.name_to_string(lv_.param_name(l))); break;
  }
  return level_fp_[l] = h.done();
}

// A reference to the constant `name`: its fingerprint, or its position when
// it is a member of `block`, the block being hashed.
void TypeChecker::ref_fp(Hasher& h, NameIdx name, uint32_t block) {
  auto it = ex_.decl_by_name.find(name);
  if (it == ex_.decl_by_name.end()) {
    h.tag("unknown").str(ex_.name_to_string(name));
  } else if (block != kNoBlock && ex_.decl(it->second).block == block) {
    h.tag("self").num(member_index(it->second));
  } else {
    h.tag("decl").hash(decl_fingerprint(it->second));
  }
}

Hash TypeChecker::expr_fp(Idx e, uint32_t block) {
  const uint64_t key = (uint64_t{block + 1u} << 32) | e;  // kNoBlock + 1 is 0
  if (auto it = expr_fp_.find(key); it != expr_fp_.end()) return it->second;
  ensure_lasting(e, decl_start_.exprs, "term");
  const ExprNode n = ex_.exprs[e];
  Hasher h;
  switch (n.kind) {
    case ExprKind::BVar: h.tag("bvar").num(n.a); break;
    case ExprKind::FVar: h.tag("fvar").num(n.a); break;
    case ExprKind::Sort: h.tag("sort").hash(level_fp(n.a)); break;
    case ExprKind::Const: {
      h.tag("const");
      ref_fp(h, x_.const_name(e), block);
      const std::vector<Idx> ls = x_.const_levels(e);
      h.num(ls.size());
      for (Idx l : ls) h.hash(level_fp(l));
      break;
    }
    case ExprKind::App: h.tag("app").hash(expr_fp(n.a, block)).hash(expr_fp(n.b, block)); break;
    case ExprKind::Lam: h.tag("lam").hash(expr_fp(x_.binding_domain(e), block)).hash(expr_fp(x_.binding_body(e), block)); break;
    case ExprKind::Pi: h.tag("pi").hash(expr_fp(x_.binding_domain(e), block)).hash(expr_fp(x_.binding_body(e), block)); break;
    case ExprKind::Let:
      h.tag("let").hash(expr_fp(x_.let_type(e), block)).hash(expr_fp(x_.let_value(e), block));
      h.hash(expr_fp(x_.let_body(e), block));
      break;
    // In decimal, as when the literals were digits: the fingerprints in
    // nat_fingerprints.inc were taken that way, and the numbers here are small.
    case ExprKind::NatLit: h.tag("natlit").str(x_.nat_value(e).get_str()); break;
    case ExprKind::StrLit: h.tag("strlit").str(x_.str_value(e)); break;
    case ExprKind::Proj:
      h.tag("proj");
      ref_fp(h, x_.proj_sname(e), block);
      h.num(x_.proj_idx(e)).hash(expr_fp(x_.proj_expr(e), block));
      break;
    case ExprKind::MData: return expr_fp_[key] = expr_fp(n.a, block);
  }
  return expr_fp_[key] = h.done();
}

// The names and universe parameters of a declaration.
void TypeChecker::header_fp(Hasher& h, const Decl& d) {
  h.str(ex_.name_to_string(d.name)).num(d.lparams.size());
  for (NameIdx p : d.lparams) h.str(ex_.name_to_string(p));
}

Hash TypeChecker::block_fp(uint32_t b) {
  if (auto it = block_fp_.find(b); it != block_fp_.end()) return it->second;
  const InductBlock& blk = ex_.blocks[b];
  Hasher h;
  h.tag("block");
  auto member = [&](NameIdx name) {  // a member of this block, by name
    auto it = ex_.decl_by_name.find(name);
    h.num(it == ex_.decl_by_name.end() ? UINT32_MAX : member_index(it->second));
  };
  for (DeclIdx t : blk.types) {
    const Decl& d = ex_.decl(t);
    h.tag("type");
    header_fp(h, d);
    h.hash(expr_fp(d.type.as_written(), b)).num(d.num_params).num(d.num_indices).num(d.ctors.size());
    for (NameIdx c : d.ctors) member(c);
  }
  for (DeclIdx c : blk.ctors) {
    const Decl& d = ex_.decl(c);
    h.tag("ctor");
    header_fp(h, d);
    h.hash(expr_fp(d.type.as_written(), b));
    member(d.induct);
    h.num(d.cidx).num(d.num_params).num(d.num_fields);
  }
  for (DeclIdx r : blk.recs) {
    const Decl& d = ex_.decl(r);
    h.tag("rec");
    header_fp(h, d);
    h.hash(expr_fp(d.type.as_written(), b)).num(d.num_params).num(d.num_indices).num(d.num_motives).num(d.num_minors);
    h.num(d.k).num(d.rules.size());
    for (const RecRule& rule : d.rules) {
      member(rule.ctor);
      h.num(rule.nfields).hash(expr_fp(rule.rhs.as_written(), b));
    }
  }
  return block_fp_[b] = h.done();
}

Hash TypeChecker::decl_fingerprint(DeclIdx di) {
  if (fp_state_.size() < ex_.decls.size()) {
    fp_state_.resize(ex_.decls.size(), FpState::NotYet);
    fp_.resize(ex_.decls.size());
  }
  const uint32_t i = std::to_underlying(di);
  if (fp_state_[i] == FpState::Done) return fp_[i];
  // A declaration that reaches itself through others: not Lean's.
  if (fp_state_[i] == FpState::Computing) return sha256("a cycle");
  fp_state_[i] = FpState::Computing;
  const Decl& d = ex_.decl(di);
  Hasher h;
  switch (d.kind) {
    case DeclKind::Induct:
    case DeclKind::Ctor:
    case DeclKind::Rec: h.tag("member").hash(block_fp(d.block)).num(member_index(di)); break;
    case DeclKind::Axiom:
      h.tag("axiom");
      header_fp(h, d);
      h.hash(expr_fp(d.type.as_written(), kNoBlock));
      break;
    case DeclKind::Def:
      h.tag("def");
      header_fp(h, d);
      h.hash(expr_fp(d.type.as_written(), kNoBlock)).hash(expr_fp(d.value.as_written(), kNoBlock));
      break;
    case DeclKind::Thm:  // the statement, not the proof
      h.tag("thm");
      header_fp(h, d);
      h.hash(expr_fp(d.type.as_written(), kNoBlock));
      break;
    case DeclKind::Opaque:  // the value never unfolds
      h.tag("opaque");
      header_fp(h, d);
      h.hash(expr_fp(d.type.as_written(), kNoBlock));
      break;
    case DeclKind::Quot:
      h.tag("quot").num(static_cast<uint64_t>(d.quot));
      header_fp(h, d);
      h.hash(expr_fp(d.type.as_written(), kNoBlock));
      break;
  }
  fp_[i] = h.done();
  fp_state_[i] = FpState::Done;
  return fp_[i];
}

}  // namespace cxxlean
