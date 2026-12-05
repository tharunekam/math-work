// Full 13-direction projection census in a partial six-uniform linear space.
// Adapted from the full-design W124 census and W08 ProjectionSearch.cpp.
// A prospective projected plane must have every internal pair covered.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

// 66-point bitsets. Bit 0 denotes design point 1.
using Mask = unsigned __int128;
constexpr Mask universe = (Mask(1) << 66) - 1;
Mask bit(int i) { return Mask(1) << i; }
int count(Mask a) {
  return std::popcount(static_cast<std::uint64_t>(a))
       + std::popcount(static_cast<std::uint64_t>(a >> 64));
}

struct Search {
  std::vector<Mask> blocks;
  std::array<Mask,66> nonneighbors{};
  unsigned long long nodes = 0;
  std::vector<Mask> witnesses;

  void extend(Mask chosen, Mask excluded) {
    ++nodes;
    if (count(chosen) > 13) return;
    Mask blocked = excluded;
    for (int i = 0; i < 66; ++i)
      if (chosen & bit(i)) blocked |= nonneighbors[i];
    if (chosen & blocked) return;
    std::vector<Mask> needs;
    for (Mask block : blocks) {
      int n = count(chosen & block);
      if (n > 3) return;
      if (n == 3) blocked |= block & ~chosen;
      if (n == 2) needs.push_back(block & ~chosen);
    }
    if (count(universe & ~blocked) < 13) return;
    if (count(chosen) == 13) {
      if (!needs.empty()) return;
      witnesses.push_back(chosen);
      return;
    }
    if (needs.empty()) {
      // For completeness this also explores supersets of smaller closed point sets.
      Mask available = universe & ~(chosen | blocked);
      while (available) {
        Mask next = available & -available;
        extend(chosen | next, blocked);
        blocked |= next;
        available ^= next;
      }
      return;
    }
    Mask options = universe;
    for (Mask need : needs) {
      Mask allowed = need & ~blocked;
      if (!allowed) return;
      if (count(allowed) < count(options)) options = allowed;
    }
    // The selected two-point block needs exactly one further member.
    while (options) {
      Mask next = options & -options;
      extend(chosen | next, blocked);
      blocked |= next;
      options ^= next;
    }
    return;
  }
};

int main() {
  Search search;
  std::array<std::array<int,66>,66> pairs{};
  while (std::cin >> std::ws && std::cin.peek() != std::char_traits<char>::eof()) {
    Mask block = 0;
    for (int j = 0; j < 6; ++j) {
      int point;
      if (!(std::cin >> point) || point < 1 || point > 66) throw std::runtime_error("point");
      block |= bit(point-1);
    }
    if (count(block) != 6) throw std::runtime_error("block size");
    for (int j = 0; j < 66; ++j) for (int k = j+1; k < 66; ++k)
      if ((block & bit(j)) && (block & bit(k))) ++pairs[j][k];
    search.blocks.push_back(block);
  }
  int extra;
  if (std::cin >> extra) throw std::runtime_error("unexpected trailing data");
  for (int j = 0; j < 66; ++j) for (int k = j+1; k < 66; ++k)
    if (pairs[j][k] > 1) throw std::runtime_error("pair multiplicity");
    else if (!pairs[j][k]) {search.nonneighbors[j]|=bit(k);search.nonneighbors[k]|=bit(j);}
  search.extend(0, 0);
  std::sort(search.witnesses.begin(), search.witnesses.end());
  if (std::adjacent_find(search.witnesses.begin(), search.witnesses.end()) != search.witnesses.end())
    throw std::runtime_error("repeated projection");
  std::cout << "{\"nodes\":" << search.nodes << ",\"projections\":[";
  bool first_set = true;
  for (Mask witness : search.witnesses) {
    if (!first_set) std::cout << ',';
    std::cout << '[';
    bool first_point = true;
    for (int i = 0; i < 66; ++i) if (witness & bit(i)) {
      if (!first_point) std::cout << ',';
      std::cout << i+1;
      first_point = false;
    }
    std::cout << ']';
    first_set = false;
  }
  std::cout << "]}\n";
}
