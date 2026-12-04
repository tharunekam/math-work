#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

struct Place {
  int prime;
  std::array<int, 15> basis;
  std::vector<int> mask;
};

int residue(int value, int prime) {
  return (value % prime + prime) % prime;
}

std::vector<int16_t> half_box(const std::vector<Place>& places, int offset, int length) {
  int count = 1;
  for (int k = 0; k < length; ++k) count *= 3;
  std::vector<int16_t> sums(count * places.size());
  for (int i = 0; i < count; ++i) {
    int code = i;
    std::vector<int> coefficients(length);
    for (int k = 0; k < length; ++k) {
      coefficients[k] = code % 3 - 1;
      code /= 3;
    }
    for (size_t h = 0; h < places.size(); ++h) {
      int sum = 0;
      for (int k = 0; k < length; ++k) sum += coefficients[k] * places[h].basis[offset + k];
      sums[i * places.size() + h] = residue(sum, places[h].prime);
    }
  }
  return sums;
}

int main() {
  int count, all_masks, denominator_count;
  if (!(std::cin >> count >> all_masks >> denominator_count) || count <= 0) return 1;
  std::vector<int> denominators(denominator_count);
  for (auto& d : denominators) std::cin >> d;
  std::vector<Place> places(count);
  for (auto& place : places) {
    std::cin >> place.prime;
    for (auto& x : place.basis) std::cin >> x;
    place.mask.resize(place.prime);
    for (auto& x : place.mask) std::cin >> x;
  }
  if (!std::cin) return 1;
  auto left = half_box(places, 0, 7);
  auto right = half_box(places, 7, 8);
  long long tested = 0, hits = 0;
  for (int d : denominators) {
    std::vector<std::vector<int>> allows(count);
    for (int h = 0; h < count; ++h) {
      int p = places[h].prime, inverse = 1;
      if (std::gcd(p, d) != 1) return 1;
      while (inverse * d % p != 1) ++inverse;
      allows[h].resize(2 * p);
      for (int j = 0; j < 2 * p; ++j) allows[h][j] = places[h].mask[j * inverse % p];
    }
    for (int i = 0; i < 2187; ++i) {
      for (int j = 0; j < 6561; ++j) {
        int mask = all_masks;
        for (int h = 0; h < count && mask; ++h) {
          mask &= allows[h][left[i * count + h] + right[j * count + h]];
        }
        ++tested;
        if (mask) {
          ++hits;
          std::cout << "candidate " << d << " " << i << " " << j << " " << mask << "\n";
        }
      }
    }
  }
  std::cout << tested << " " << hits << "\n";
}
