#include <algorithm>
#include <array>
#include <cassert>
#include <cstdio>

using Counts = std::array<int, 10>;

Counts counts{};
Counts best{};
std::array<long long, 10> passed{}, ties{};
long long all = 0;

void check() {
  ++all;
  int m = 9, n = 0, squares = 0;
  while (counts[m] == 0) --m;
  for (int w = 1; w <= m; ++w) {
    n += counts[w];
    squares += w*w*counts[w];
  }
  if (n < 9*m+1) return;
  int prefix = 0, high_weight = 0;
  for (int w = m; w > 0; --w) {
    for (int i = 0; i < counts[w]; ++i) {
      ++prefix;
      high_weight += w;
      // Tight balanced allocation of these incidences across 72 planes.
      int lower = 3*high_weight/72;
      int rem = 3*high_weight % 72;
      int required = 72*(lower*(lower-1)/2) + rem*lower;
      if (prefix*(prefix-1)/2 < required) return;
    }
  }
  ++passed[m];
  if (squares > best[m]) {
    best[m] = squares;
    ties[m] = 0;
  }
  if (squares == best[m]) ++ties[m];
  if (squares > 288) {
    std::printf("histogram S=%d:", squares);
    for (int w = 1; w <= m; ++w) std::printf(" %d", counts[w]);
    std::puts("");
  }
}
void enumerate(int w, int left) {
  if (w == 1) {
    counts[1] = left;
    check();
    return;
  }
  for (int c = 0; c*w <= left; ++c) {
    counts[w] = c;
    enumerate(w-1, left-c*w);
  }
}
int main() {
  enumerate(9,96);
  for (int m = 1; m <= 9; ++m)
    std::printf("m=%d feasible=%lld max=%d ties=%lld\n", m, passed[m], best[m], ties[m]);
  std::printf("Total histograms checked = %lld\n", all);
}
