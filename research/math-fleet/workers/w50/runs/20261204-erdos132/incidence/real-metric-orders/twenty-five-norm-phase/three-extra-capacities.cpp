// Enumerate supports up to translations, nonzero F25 scalars and conjugation.
// A norm bank with E physical pairs can hold at most floor(E/(s+4))
// abundant lengths when the configuration has s+3 points.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint32_t;
constexpr int digits = 25;
constexpr Mask limit = Mask{1} << digits;
using Permutation = std::array<Mask, digits>;

int mod5(int x) { return (x % 5 + 5) % 5; }
int pack(int x, int y) { return mod5(x) + 5 * mod5(y); }
int norm(int x, int y) { return mod5(x*x + 2*y*y); }

std::vector<Permutation> similarities() {
  std::vector<Permutation> transformations;
  for (int translation = 0; translation < digits; ++translation)
    for (int scalar = 1; scalar < digits; ++scalar)
      for (int conjugation : {-1,1}) {
        Permutation p;
        for (int v = 0; v < digits; ++v) {
          const int x = v % 5, y = conjugation * (v / 5);
          const int X = scalar % 5, Y = scalar / 5;
          p[v] = Mask{1} << pack(translation % 5 + X*x - 2*Y*y,
                                  translation / 5 + X*y + Y*x);
        }
        transformations.push_back(p);
      }
  return transformations;
}

struct Census {
  int sites, threshold;
  int differences[digits][digits]{};
  std::int64_t supports = 0, orbits = 0, placements = 0;
  std::array<std::int64_t,16> histogram{};
  std::int64_t candidates = 0, afterDoublePair = 0, afterBisectors = 0;
  std::int64_t middleCandidates = 0, middleWrongProfile = 0;
  int maxQuota = 0;

  explicit Census(int s) : sites(s), threshold(s+4) {
    for (int i = 0; i < digits; ++i) for (int j = 0; j < digits; ++j)
      differences[i][j] = norm(i%5 - j%5, i/5 - j/5);
  }
  void support(const std::vector<int>& v) {
    int old[5]{}, degree[digits][5]{};
    for (int i = 0; i < sites; ++i) for (int j = 0; j < i; ++j) {
      const int h = differences[v[i]][v[j]];
      ++old[h]; ++degree[i][h]; ++degree[j][h];
    }
    for (int i = 0; i < sites; ++i) for (int j = 0; j < i; ++j)
      for (int k = 0; k < j; ++k) {
        ++placements;
        std::array<int,5> weighted{}, quota{};
        for (int h = 1; h <= 4; ++h)
          weighted[h] = old[h] + degree[i][h] + degree[j][h] + degree[k][h];
        const std::array<int,3> extraBanks = {
          differences[v[i]][v[j]], differences[v[i]][v[k]], differences[v[j]][v[k]]};
        for (int h : extraBanks) ++weighted[h];
        int total = 0;
        for (int h = 1; h <= 4; ++h) {
          quota[h] = weighted[h]/threshold;
          total += quota[h];
        }
        ++histogram.at(total);
        maxQuota = std::max(maxQuota,total);
        if (sites >= 19 && sites <= 22 && total >= 9) {
          ++middleCandidates;
          auto sorted = quota;
          std::sort(sorted.begin()+1, sorted.end());
          if (sorted != std::array<int,5>{0,2,2,2,3}) ++middleWrongProfile;
        }
        if (sites != 10 && sites != 12) continue;
        const int necessary = sites == 10 ? 5 : 6;
        if (total < necessary || *std::min_element(quota.begin()+1,quota.end()) < 1) continue;
        ++candidates;
        if (std::any_of(extraBanks.begin(),extraBanks.end(),
                        [&](int h) { return quota[h] == 1; })) continue;
        ++afterDoublePair;
        bool possible = true;
        for (int center : {v[i],v[j],v[k]}) {
          int dx = 0, dy = 0;
          for (int endpoint : v) {
            if (endpoint == center || quota[differences[center][endpoint]] != 1) continue;
            const int x = mod5(endpoint%5 - center%5), y = mod5(endpoint/5 - center/5);
            if (dx == 0 && dy == 0) { dx = x; dy = y; }
            else if (mod5(dx*y - dy*x) != 0) { possible = false; break; }
          }
          if (!possible) break;
        }
        if (possible) ++afterBisectors;
      }
  }
};

int main(int argc, char** argv) {
  if (argc != 2) throw std::invalid_argument("pass a digit count from 8 through 25");
  const int size = std::atoi(argv[1]);
  if (size < 8 || size > 25) throw std::invalid_argument("digit count out of range");
  Census census(size);
  const auto transformations = similarities();
  std::vector<std::uint8_t> seen(limit);
  for (Mask m = (Mask{1} << size)-1; m < limit;) {
    ++census.supports;
    if (!seen[m]) {
      ++census.orbits;
      std::vector<int> occupied;
      for (int v = 0; v < digits; ++v) if ((m >> v) & 1) occupied.push_back(v);
      for (const auto& p : transformations) {
        Mask image = 0;
        for (int v : occupied) image |= p[v];
        seen[image] = 1;
      }
      census.support(occupied);
    }
    const Mask low = m & -m, next = m + low;
    m = next | (((next ^ m) / low) >> 2);
  }
  const auto& c = census;
  std::cout << "{\"s\":" << size << ",\"supports\":" << c.supports
    << ",\"similarityOrbits\":" << c.orbits << ",\"placements\":" << c.placements
    << ",\"maximumTotalQuota\":" << c.maxQuota << ",\"quotaHistogram\":[";
  for (int j = 0; j < 16; ++j) std::cout << (j ? "," : "") << c.histogram[j];
  std::cout << "],\"smallCandidates\":" << c.candidates
    << ",\"afterDoublePair\":" << c.afterDoublePair
    << ",\"afterBisectors\":" << c.afterBisectors
    << ",\"middleCandidates\":" << c.middleCandidates
    << ",\"middleWrongProfile\":" << c.middleWrongProfile << "}\n";
  return (c.afterBisectors || c.middleWrongProfile) ? 1 : 0;
}
