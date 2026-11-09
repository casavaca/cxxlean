// SHA-256 (FIPS 180-4), for the fingerprints of fingerprint.cpp. A
// cryptographic hash, so that nobody can build a forged definition with the
// fingerprint of a real one.
#pragma once

#include <array>
#include <cstdint>
#include <string>

namespace cxxlean {

using Hash = std::array<uint8_t, 32>;

Hash sha256(const std::string& data);
std::string to_hex(const Hash& h);

}  // namespace cxxlean
