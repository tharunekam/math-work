// Direct triple counting for A262982 through one million.
// Totients are calculated independently by trial prime factorization.
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>

unsigned phi(unsigned y) {
  unsigned ans = y;
  for (unsigned p = 2; p * p <= y; ++p) {
    if (y % p) continue;
    ans -= ans / p;
    do { y /= p; } while (y % p == 0);
  }
  if (y > 1) ans -= ans / y;
  return ans;
}
int main() {
  constexpr unsigned limit = 1000000;
  std::vector<std::uint8_t> count(limit + 1, 0);
  unsigned y;
  std::vector<unsigned> ys;
  while (std::cin >> y) {
    if (y == 0 || y > 2200) return 2;
    ys.push_back(y);
  }
  if (!std::cin.eof() || ys.empty() ||
      !std::is_sorted(ys.begin(), ys.end()) ||
      std::adjacent_find(ys.begin(), ys.end()) != ys.end()) return 3;
  std::uint64_t triples = 0;
  for (unsigned item : ys) {
    unsigned t = item * phi(item);
    for (unsigned x = 0; x <= 31; ++x) {
      unsigned square = x * x;
      unsigned base = square * square + t;
      for (unsigned z = 1; z * (z + 1) / 2 + base <= limit; ++z) {
        unsigned n = z * (z + 1) / 2 + base;
        count[n] = std::min<unsigned>(2, count[n] + 1);
        ++triples;
      }
    }
  }
  const std::vector<unsigned> allowed = {
    2, 6, 20, 26, 40, 82, 89, 105, 305, 416, 470, 725, 6135, 25430, 90285};
  std::vector<unsigned> single;
  for (unsigned n = 2; n <= limit; ++n) {
    if (count[n] == 0) { std::cerr << "No representation " << n; return 4; }
    if (count[n] == 1) {
      if (!std::binary_search(allowed.begin(), allowed.end(), n)) {
        std::cerr << "Single outside explicit exception set " << n; return 5;
      }
      single.push_back(n);
    }
  }
  std::cout << "{\"bound\":" << limit << ",\"inputs\":" << limit - 1
            << ",\"totient_rows\":" << ys.size() << ",\"triples\":" << triples
            << ",\"unrepresented\":0,\"singletons\":[";
  for (unsigned i = 0; i < single.size(); ++i) {
    if (i) std::cout << ',';
    std::cout << single[i];
  }
  std::cout << "]}\n";
}
