#include "json.hpp"

namespace cxxlean::json {

namespace {
constexpr unsigned kMaxDepth = 64;

void append_utf8(std::string& out, uint32_t cp) {
  if (cp < 0x80) {
    out += static_cast<char>(cp);
  } else if (cp < 0x800) {
    out += static_cast<char>(0xC0 | (cp >> 6));
    out += static_cast<char>(0x80 | (cp & 0x3F));
  } else if (cp < 0x10000) {
    out += static_cast<char>(0xE0 | (cp >> 12));
    out += static_cast<char>(0x80 | ((cp >> 6) & 0x3F));
    out += static_cast<char>(0x80 | (cp & 0x3F));
  } else {
    out += static_cast<char>(0xF0 | (cp >> 18));
    out += static_cast<char>(0x80 | ((cp >> 12) & 0x3F));
    out += static_cast<char>(0x80 | ((cp >> 6) & 0x3F));
    out += static_cast<char>(0x80 | (cp & 0x3F));
  }
}

int hex_digit(char c) {
  if (c >= '0' && c <= '9') return c - '0';
  if (c >= 'a' && c <= 'f') return c - 'a' + 10;
  if (c >= 'A' && c <= 'F') return c - 'A' + 10;
  return -1;
}
}  // namespace

Kind Ref::kind() const { return doc_->nodes_[id_].kind; }

Ref Ref::get(std::string_view key) const {
  if (!is(Kind::Object)) return {};
  for (uint32_t c = doc_->nodes_[id_].first; c != kNoNode; c = doc_->nodes_[c].next) {
    // Keys are a few letters: comparing them in place is quicker than a
    // call to memcmp, which operator== makes.
    const std::string_view k = doc_->nodes_[c].key;
    if (k.size() != key.size()) continue;
    size_t i = 0;
    while (i < k.size() && k[i] == key[i]) ++i;
    if (i == k.size()) return Ref(doc_, c);
  }
  return {};
}

Ref Ref::first() const { return *this ? Ref(doc_, doc_->nodes_[id_].first) : Ref(); }
Ref Ref::next() const { return *this ? Ref(doc_, doc_->nodes_[id_].next) : Ref(); }
std::string_view Ref::key() const { return *this ? doc_->nodes_[id_].key : std::string_view(); }

size_t Ref::size() const {
  size_t n = 0;
  for (Ref c = first(); c; c = c.next()) ++n;
  return n;
}

std::optional<uint64_t> Ref::as_u64() const {
  if (!is(Kind::Number)) return std::nullopt;
  std::string_view t = doc_->nodes_[id_].text;
  // Up to 19 digits always fit in 64 bits; 20 digits fit up to UINT64_MAX,
  // and digit strings of the same length compare as numbers.
  if (t.empty() || t.size() > 20 || (t.size() == 20 && t > "18446744073709551615")) return std::nullopt;
  uint64_t v = 0;
  for (char c : t) {
    if (c < '0' || c > '9') return std::nullopt;
    v = v * 10 + static_cast<uint64_t>(c - '0');
  }
  return v;
}

std::optional<std::string_view> Ref::as_str() const {
  if (!is(Kind::String)) return std::nullopt;
  return doc_->nodes_[id_].text;
}

std::optional<bool> Ref::as_bool() const {
  if (!is(Kind::Bool)) return std::nullopt;
  return doc_->nodes_[id_].boolean;
}

bool Doc::fail(const char* msg) {
  if (!error_) error_ = msg;
  return false;
}

void Doc::skip_ws() {
  while (pos_ < in_.size() &&
         (in_[pos_] == ' ' || in_[pos_] == '\t' || in_[pos_] == '\r' || in_[pos_] == '\n'))
    ++pos_;
}

bool Doc::parse(std::string_view line, std::string& error) {
  nodes_.clear();
  decoded_.clear();
  in_ = line;
  pos_ = 0;
  depth_ = 0;
  error_ = nullptr;
  skip_ws();
  uint32_t root = parse_value({});
  skip_ws();
  if (root == kNoNode || error_) {
    error = error_ ? error_ : "malformed JSON";
    return false;
  }
  if (pos_ != in_.size()) {
    error = "trailing characters after JSON value";
    return false;
  }
  return true;
}

bool Doc::parse_string(std::string_view& out) {
  // in_[pos_] == '"'
  size_t start = ++pos_;
  while (pos_ < in_.size() && in_[pos_] != '"' && in_[pos_] != '\\') {
    if (static_cast<unsigned char>(in_[pos_]) < 0x20) return fail("control character in string");
    ++pos_;
  }
  if (pos_ >= in_.size()) return fail("unterminated string");
  if (in_[pos_] == '"') {
    out = in_.substr(start, pos_ - start);
    ++pos_;
    return true;
  }
  std::string& s = decoded_.emplace_back(in_.substr(start, pos_ - start));
  while (pos_ < in_.size()) {
    char c = in_[pos_++];
    if (c == '"') {
      out = s;
      return true;
    }
    if (static_cast<unsigned char>(c) < 0x20) return fail("control character in string");
    if (c != '\\') {
      s += c;
      continue;
    }
    if (pos_ >= in_.size()) break;
    char e = in_[pos_++];
    switch (e) {
      case '"': s += '"'; break;
      case '\\': s += '\\'; break;
      case '/': s += '/'; break;
      case 'b': s += '\b'; break;
      case 'f': s += '\f'; break;
      case 'n': s += '\n'; break;
      case 'r': s += '\r'; break;
      case 't': s += '\t'; break;
      case 'u': {
        auto read4 = [&](uint32_t& v) {
          if (pos_ + 4 > in_.size()) return false;
          v = 0;
          for (int i = 0; i < 4; ++i) {
            int d = hex_digit(in_[pos_ + i]);
            if (d < 0) return false;
            v = v * 16 + static_cast<uint32_t>(d);
          }
          pos_ += 4;
          return true;
        };
        uint32_t cp;
        if (!read4(cp)) return fail("bad \\u escape");
        if (cp >= 0xD800 && cp < 0xDC00) {
          uint32_t lo;
          if (pos_ + 2 > in_.size() || in_[pos_] != '\\' || in_[pos_ + 1] != 'u')
            return fail("unpaired surrogate");
          pos_ += 2;
          if (!read4(lo) || lo < 0xDC00 || lo >= 0xE000) return fail("unpaired surrogate");
          cp = 0x10000 + ((cp - 0xD800) << 10) + (lo - 0xDC00);
        } else if (cp >= 0xDC00 && cp < 0xE000) {
          return fail("unpaired surrogate");
        }
        append_utf8(s, cp);
        break;
      }
      default:
        return fail("bad escape");
    }
  }
  return fail("unterminated string");
}

uint32_t Doc::parse_value(std::string_view key) {
  if (pos_ >= in_.size()) {
    fail("unexpected end of input");
    return kNoNode;
  }
  uint32_t id = static_cast<uint32_t>(nodes_.size());
  nodes_.emplace_back();
  nodes_[id].key = key;
  char c = in_[pos_];
  if (c == '{' || c == '[') {
    bool is_obj = c == '{';
    nodes_[id].kind = is_obj ? Kind::Object : Kind::Array;
    if (++depth_ > kMaxDepth) {
      fail("nesting too deep");
      return kNoNode;
    }
    ++pos_;
    skip_ws();
    char close = is_obj ? '}' : ']';
    uint32_t last = kNoNode;
    if (pos_ < in_.size() && in_[pos_] == close) {
      ++pos_;
    } else {
      while (true) {
        std::string_view k;
        if (is_obj) {
          if (pos_ >= in_.size() || in_[pos_] != '"') {
            fail("expected member name");
            return kNoNode;
          }
          if (!parse_string(k)) return kNoNode;
          skip_ws();
          if (pos_ >= in_.size() || in_[pos_] != ':') {
            fail("expected ':'");
            return kNoNode;
          }
          ++pos_;
          skip_ws();
        }
        uint32_t child = parse_value(k);
        if (child == kNoNode) return kNoNode;
        if (last == kNoNode)
          nodes_[id].first = child;
        else
          nodes_[last].next = child;
        last = child;
        skip_ws();
        if (pos_ < in_.size() && in_[pos_] == ',') {
          ++pos_;
          skip_ws();
          continue;
        }
        if (pos_ < in_.size() && in_[pos_] == close) {
          ++pos_;
          break;
        }
        fail(is_obj ? "expected ',' or '}'" : "expected ',' or ']'");
        return kNoNode;
      }
    }
    --depth_;
    return id;
  }
  if (c == '"') {
    std::string_view s;
    if (!parse_string(s)) return kNoNode;
    nodes_[id].kind = Kind::String;
    nodes_[id].text = s;
    return id;
  }
  if (c == '-' || (c >= '0' && c <= '9')) {
    size_t start = pos_;
    if (in_[pos_] == '-') ++pos_;
    while (pos_ < in_.size()) {
      char d = in_[pos_];
      if ((d >= '0' && d <= '9') || d == '.' || d == 'e' || d == 'E' || d == '+' || d == '-')
        ++pos_;
      else
        break;
    }
    nodes_[id].kind = Kind::Number;
    nodes_[id].text = in_.substr(start, pos_ - start);
    return id;
  }
  auto literal = [&](std::string_view word) {
    if (in_.substr(pos_, word.size()) != word) return false;
    pos_ += word.size();
    return true;
  };
  if (literal("true")) {
    nodes_[id].kind = Kind::Bool;
    nodes_[id].boolean = true;
    return id;
  }
  if (literal("false")) {
    nodes_[id].kind = Kind::Bool;
    return id;
  }
  if (literal("null")) return id;
  fail("unexpected character");
  return kNoNode;
}

}  // namespace cxxlean::json
