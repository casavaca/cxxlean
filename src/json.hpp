// A small JSON parser for one ndjson line.
//
// Every line of a lean4export file is a small JSON object, so the parser
// builds a throwaway tree per line: nodes live in one vector and children are
// linked through `first` / `next`. Strings without escapes point into the
// input line; decoded strings live in `Doc::decoded_`.
#pragma once

#include <cstdint>
#include <deque>
#include <optional>
#include <string>
#include <string_view>
#include <vector>

namespace cxxlean::json {

enum class Kind : uint8_t { Null, Bool, Number, String, Array, Object };

constexpr uint32_t kNoNode = UINT32_MAX;

struct Node {
  Kind kind = Kind::Null;
  bool boolean = false;
  uint32_t first = kNoNode;  // first child of an array or object
  uint32_t next = kNoNode;   // next sibling
  std::string_view key;      // member name, when the parent is an object
  std::string_view text;     // string contents, or the number literal
};

class Doc;

// A handle to a node of a parsed line. Lookups that fail return an empty Ref.
class Ref {
 public:
  Ref() = default;
  Ref(const Doc* doc, uint32_t id) : doc_(doc), id_(id) {}

  explicit operator bool() const { return doc_ != nullptr && id_ != kNoNode; }
  Kind kind() const;
  bool is(Kind k) const { return *this && kind() == k; }

  Ref get(std::string_view key) const;  // object member
  Ref first() const;                    // first child
  Ref next() const;                     // next sibling
  std::string_view key() const;
  size_t size() const;  // number of children

  std::optional<uint64_t> as_u64() const;  // non-negative integer
  std::optional<std::string_view> as_str() const;
  std::optional<bool> as_bool() const;

 private:
  const Doc* doc_ = nullptr;
  uint32_t id_ = kNoNode;
};

class Doc {
 public:
  // Parses one JSON value that spans all of `line`, except for surrounding
  // whitespace. `line` must outlive the Doc's use. Returns false and sets
  // `error` on malformed input.
  bool parse(std::string_view line, std::string& error);
  Ref root() const { return Ref(this, nodes_.empty() ? kNoNode : 0); }

 private:
  friend class Ref;
  uint32_t parse_value(std::string_view key);
  bool parse_string(std::string_view& out);
  void skip_ws();
  bool fail(const char* msg);

  std::vector<Node> nodes_;
  std::deque<std::string> decoded_;
  std::string_view in_;
  size_t pos_ = 0;
  unsigned depth_ = 0;
  const char* error_ = nullptr;
};

}  // namespace cxxlean::json
