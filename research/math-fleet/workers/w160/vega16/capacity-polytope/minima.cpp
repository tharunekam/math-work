// Enumerate exact sparse-half and complementary-pair minima at rational Vega16 capacities.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

using Weight = std::int64_t;
using Mask = std::uint32_t;

int main() {
  int order, edgeCount, rows;
  if (!(std::cin >> order >> edgeCount >> rows) || order != 16) return 1;
  std::array<Mask, 16> graph{};
  for (int k = 0; k < edgeCount; ++k) {
    int i, j;
    std::cin >> i >> j;
    if (i < 0 || i >= j || j >= order || (graph[i] & (1u << j))) return 2;
    graph[i] |= 1u << j;
    graph[j] |= 1u << i;
  }
  for (int row = 0; row < rows; ++row) {
    std::array<Weight, 16> w{};
    std::vector<int> support;
    Weight total = 0;
    for (int i = 0; i < order; ++i) {
      if (!(std::cin >> w[i]) || w[i] < 0 || w[i] > 1000000) return 3;
      if (w[i]) support.push_back(i);
      total += w[i];
    }
    if (!total) return 4;
    const int n = support.size();
    const Mask all = (1u << n) - 1;
    std::vector<Mask> neighbors(n), original(all + 1);
    for (int i = 0; i < n; ++i)
      for (int j = 0; j < n; ++j)
        if (graph[support[i]] & (1u << support[j])) neighbors[i] |= 1u << j;
    std::vector<Weight> mass(all + 1), energy(all + 1);
    for (Mask m = 1; m <= all; ++m) {
      const int i = std::countr_zero(m);
      const Mask sub = m & (m - 1);
      mass[m] = mass[sub] + w[support[i]];
      energy[m] = energy[sub] + 2 * w[support[i]] * mass[sub & neighbors[i]];
      original[m] = original[sub] | (1u << support[i]);
    }
    Weight single = std::numeric_limits<Weight>::max(), pair = single;
    Mask singleMask = 0, pairMask = 0;
    int singlePivot = -1, pairPivot = -1;
    for (Mask m = 0; m <= all; ++m) {
      const Weight twiceGap = total - 2 * mass[m];
      if (twiceGap < 0) continue;
      const Mask complement = all ^ m;
      for (Mask bits = complement; bits; bits &= bits - 1) {
        const int j = std::countr_zero(bits);
        const int v = support[j];
        if (twiceGap > 2*w[v]) continue;
        const Weight left = energy[m] + twiceGap * mass[m & neighbors[j]];
        const Weight right = energy[complement] - twiceGap * mass[complement & neighbors[j]];
        if (left < single) {
          single = left; singleMask = original[m]; singlePivot = v;
        }
        if (left + right < pair) {
          pair = left + right; pairMask = original[m]; pairPivot = v;
        }
      }
    }
    if (singlePivot < 0 || pairPivot < 0) return 5;
    std::cout << single << ' ' << singleMask << ' ' << singlePivot << ' '
              << pair << ' ' << pairMask << ' ' << pairPivot << '\n';
  }
}
