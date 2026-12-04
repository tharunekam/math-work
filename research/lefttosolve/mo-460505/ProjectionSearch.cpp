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
  unsigned long long nodes = 0;
  Mask witness = 0;

  bool extend(Mask chosen, Mask excluded) {
    ++nodes;
    if (count(chosen) > 13) return false;
    Mask blocked = excluded;
    std::vector<Mask> needs;
    for (Mask block : blocks) {
      int n = count(chosen & block);
      if (n > 3) return false;
      if (n == 3) blocked |= block & ~chosen;
      if (n == 2) needs.push_back(block & ~chosen);
    }
    if (count(universe & ~blocked) < 13) return false;
    if (count(chosen) == 13) {
      if (!needs.empty()) return false;
      witness = chosen;
      return true;
    }
    if (needs.empty()) {
      // For completeness this also explores supersets of smaller closed point sets.
      Mask available = universe & ~(chosen | blocked);
      while (available) {
        Mask next = available & -available;
        if (extend(chosen | next, blocked)) return true;
        blocked |= next;
        available ^= next;
      }
      return false;
    }
    Mask options = universe;
    for (Mask need : needs) {
      Mask allowed = need & ~blocked;
      if (!allowed) return false;
      if (count(allowed) < count(options)) options = allowed;
    }
    // The selected two-point block needs exactly one further member.
    while (options) {
      Mask next = options & -options;
      if (extend(chosen | next, blocked)) return true;
      blocked |= next;
      options ^= next;
    }
    return false;
  }
};

int main() {
  Search search;
  std::array<std::array<int,66>,66> pairs{};
  for (int i = 0; i < 143; ++i) {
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
    if (pairs[j][k] != 1) throw std::runtime_error("pair multiplicity");
  bool found = search.extend(bit(0)|bit(1), 0);
  std::cout << "{\"anchor\":[1,2],\"exists\":" << (found?"true":"false")
            << ",\"nodes\":" << search.nodes << ",\"witness\":[";
  bool first = true;
  for (int i = 0; i < 66; ++i) if (search.witness & bit(i)) {
    if (!first) std::cout << ',';
    std::cout << i+1;
    first=false;
  }
  std::cout << "]}\n";
}
