#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

// MO-364725, W112. Run g++ -O3 -std=c++17 CarrierSigning.cpp -o carrier-signing
// followed by ./carrier-signing 7. Each printed complete dimension must have
// zero invertible representatives without an admissible forest pivot.
// Matrices with a row or column of degree <= 2 already have a forest pivot.
// Enumerating only ascending rows with low-bit prefixes in every unchanged
// column class retains the lexicographic minimum of every permutation orbit.
using Rows = std::array<int, 8>;

int bits(int x) { return __builtin_popcount(static_cast<unsigned>(x)); }

bool invertible(Rows rows, int n) {
  for (int j = 0; j < n; ++j) {
    int i = j;
    while (i < n && !(rows[i] & (1 << j))) ++i;
    if (i == n) return false;
    std::swap(rows[j], rows[i]);
    for (int k = j + 1; k < n; ++k)
      if (rows[k] & (1 << j)) rows[k] ^= rows[j];
  }
  return true;
}

bool pivot_available(const Rows& rows, int n) {
  for (int i = 0; i < n; ++i) {
    for (int j = 0; j < n; ++j) {
      if (!(rows[i] & (1 << j))) continue;
      std::array<int, 8> comp{};
      for (int b = 0; b < n; ++b) comp[b] = 1 << b;
      bool forest = true;
      for (int a = 0; a < n && forest; ++a) {
        if (a == i || !(rows[a] & (1 << j))) continue;
        int missing = rows[i] & ~rows[a];
        int joined = 0;
        while (missing) {
          int b = __builtin_ctz(static_cast<unsigned>(missing));
          missing &= missing - 1;
          if (joined & comp[b]) { forest = false; break; }
          joined |= comp[b];
        }
        for (int b = 0; b < n; ++b)
          if (joined & (1 << b)) comp[b] = joined;
      }
      if (forest) return true;
    }
  }
  return false;
}

struct Census {
  int n;
  std::int64_t forms = 0, odd = 0, hard = 0;
  Rows rows{};

  void search(int depth, int previous, const Rows& classes, int k) {
    if (depth == n) {
      for (int j = 0; j < n; ++j) {
        int degree = 0;
        for (int i = 0; i < n; ++i) degree += (rows[i] >> j) & 1;
        if (degree < 3) return;
      }
      ++forms;
      if (!invertible(rows, n)) return;
      ++odd;
      if (!pivot_available(rows,n)) {
        ++hard;
        if (hard <= 10) {
          std::cout << "hard " << n;
          for (int i = 0; i < n; ++i) std::cout << " " << rows[i];
          std::cout << "\n";
        }
      }
      return;
    }
    // A lexicographically least representative is sorted by rows and uses a
    // lowest-bit prefix in each still indistinguishable column class.
    for (int row = previous + 1; row < 1 << n; ++row) {
      if (bits(row) < 3) continue;
      Rows refined{};
      int t = 0;
      bool canonical = true;
      for (int i = 0; i < k; ++i) {
        int used = row & classes[i], unused = classes[i] ^ used;
        if (used && unused && (31 - __builtin_clz(static_cast<unsigned>(used))) >
                              __builtin_ctz(static_cast<unsigned>(unused))) {
          canonical = false;
          break;
        }
        if (used) refined[t++] = used;
        if (unused) refined[t++] = unused;
      }
      if (!canonical) continue;
      rows[depth] = row;
      search(depth+1,row,refined,t);
    }
  }
};
int main(int argc, char** argv) {
  int max_n = argc == 2 ? std::atoi(argv[1]) : 7;
  if (max_n < 1 || max_n > 7) return 1;
  for (int n = 1; n <= max_n; ++n) {
    Census c{n};
    Rows classes{}; classes[0] = (1 << n) - 1;
    c.search(0,0,classes,1);
    if (c.hard != 0) return 2;
    std::cout << "n " << n << " candidates " << c.forms << " odd " << c.odd
              << " no_forest_pivot " << c.hard << std::endl;
  }
}
