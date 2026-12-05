// Exact breadth-first enumeration in SL(2,F_p) using the two affine matrix charts.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

class FullPrimeGroup {
 public:
  explicit FullPrimeGroup(uint32_t prime)
      : p(prime), inverse(p), visited((uint64_t(p) * p * p + 63) / 64) {
    for (uint32_t d = 2; uint64_t(d) * d <= p; ++d)
      if (p % d == 0) throw std::invalid_argument("modulus must be prime");
    inverse[1] = 1;
    for (uint32_t x = 2; x < p; ++x)
      inverse[x] = p - uint64_t(p / x) * inverse[p % x] % p;
    for (uint32_t x = 1; x < p; ++x)
      if (uint64_t(x) * inverse[x] % p != 1) throw std::runtime_error("inverse table");
  }

  // If a is nonzero the free entry is b and ad=1+bc. Otherwise c is nonzero,
  // b=-1/c and the free entry is d. Thus every state denotes one full matrix.
  uint32_t encode(uint32_t a, uint32_t c, uint32_t f) const {
    return (a * p + c) * p + f;
  }

  std::vector<uint64_t> layer_sizes() {
    std::vector<uint32_t> frontier, next;
    insert(encode(1, 0, 0), frontier);
    std::vector<uint64_t> result;
    uint64_t count = 0;
    while (!frontier.empty()) {
      result.push_back(frontier.size());
      count += frontier.size();
      next.clear();
      for (uint32_t key : frontier) neighbors(key, next);
      frontier.swap(next);
    }
    if (count != uint64_t(p) * (p * p - 1)) throw std::runtime_error("group order");
    return result;
  }

 private:
  uint32_t p;
  std::vector<uint32_t> inverse;
  std::vector<uint64_t> visited;

  uint32_t neg(uint32_t x) const { return x == 0 ? 0 : p - x; }

  void insert(uint32_t key, std::vector<uint32_t>& next) {
    const uint64_t bit = uint64_t(1) << (key % 64);
    auto& word = visited[key / 64];
    if (!(word & bit)) {
      word |= bit;
      next.push_back(key);
    }
  }

  void neighbors(uint32_t key, std::vector<uint32_t>& next) {
    const uint32_t col = key / p, f = key % p;
    const uint32_t a = col / p, c = col % p;
    const uint32_t b = a ? f : neg(inverse[c]);
    const uint32_t d = a ? uint64_t(1 + b * c) * inverse[a] % p : f;
    insert(encode(b, d, b ? neg(a) : neg(c)), next);       // right multiplication by S
    insert(encode(neg(b), neg(d), b ? a : c), next);       // right multiplication by S inverse
    const uint32_t step = a ? a : c;
    const uint32_t up = f + step < p ? f + step : f + step - p;
    const uint32_t down = f >= step ? f - step : f + p - step;
    insert(col * p + up, next);                            // right multiplication by T
    insert(col * p + down, next);                          // right multiplication by T inverse
  }
};

int main(int argc, char** argv) {
  if (argc != 2) return 1;
  const uint64_t p = std::stoull(argv[1]);
  if (p < 2 || p > 1625) return 1;
  FullPrimeGroup group(static_cast<uint32_t>(p));
  const auto sizes = group.layer_sizes();
  int first_fall = -1, subsequent_rise = -1;
  for (size_t d = 0; d + 1 < sizes.size(); ++d) {
    if (sizes[d + 1] < sizes[d] && first_fall < 0) first_fall = d;
    if (sizes[d + 1] > sizes[d] && first_fall >= 0) { subsequent_rise = d; break; }
  }
  std::cout << "{\"n\":" << p << ",\"full_group_order\":" << p * (p * p - 1) << ",\"layers\":[";
  for (size_t d = 0; d < sizes.size(); ++d) std::cout << (d ? "," : "") << sizes[d];
  std::cout << "],\"violation\":";
  if (subsequent_rise >= 0) std::cout << "[" << first_fall << "," << subsequent_rise << "]";
  else std::cout << "null";
  std::cout << "}\n";
  return subsequent_rise >= 0 ? 2 : 0;
}
