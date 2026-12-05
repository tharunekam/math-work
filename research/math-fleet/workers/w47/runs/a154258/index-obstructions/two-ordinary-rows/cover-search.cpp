#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Mask = std::array<Word, 32>;

struct Bin {
  std::string residue;
  Mask mask{};
};
struct Group {
  std::string prime;
  std::vector<Bin> bins;
};
struct Candidate {
  int group, capacity, usable;
};
struct Choice {
  int group, bin, hits;
};

class CoverSearch {
 public:
  std::vector<Group> groups;
  std::vector<Choice> selected;
  Mask uncovered{};
  std::uint64_t nodes = 0, cuts = 0;
  int wordCount;

  explicit CoverSearch(int words) : wordCount(words) {}
  int intersectionSize(const Mask &a, const Mask &b) const {
    int sum = 0;
    for (int i = 0; i < wordCount; ++i) sum += std::popcount(a[i] & b[i]);
    return sum;
  }
  bool visit(const Mask &mask, int size, const std::vector<int> &available, int slots) {
    ++nodes;
    if (size <= 2 * slots) {
      uncovered = mask;
      return true;
    }
    if (slots == 0 || available.empty()) return false;
    std::vector<Candidate> active;
    active.reserve(available.size());
    for (int i : available) {
      int capacity = 2, usable = 0;
      for (const Bin &bin : groups[i].bins) {
        int count = intersectionSize(mask, bin.mask);
        if (count > 2) {
          ++usable;
          capacity = std::max(capacity, count);
        }
      }
      if (usable) active.push_back({i, capacity, usable});
    }
    if (active.empty()) return false;
    std::stable_sort(active.begin(), active.end(), [](const Candidate &a, const Candidate &b) {
      if (a.capacity != b.capacity) return a.capacity > b.capacity;
      return a.usable < b.usable;
    });
    int upper = 2 * slots;
    for (int i = 0; i < slots && i < static_cast<int>(active.size()); ++i)
      upper += active[i].capacity - 2;
    if (upper < size) {
      ++cuts;
      return false;
    }
    const Candidate &best = active.front();
    int others = upper - best.capacity;
    std::vector<int> next;
    for (std::size_t i = 1; i < active.size(); ++i) next.push_back(active[i].group);
    std::vector<Choice> choices;
    const auto &bins = groups[best.group].bins;
    for (int j = 0; j < static_cast<int>(bins.size()); ++j) {
      int count = intersectionSize(mask, bins[j].mask);
      if (count > 2 && others + count >= size) choices.push_back({best.group, j, count});
    }
    std::stable_sort(choices.begin(), choices.end(), [](const Choice &a, const Choice &b) {
      return a.hits > b.hits;
    });
    for (const Choice &choice : choices) {
      Mask remaining{};
      for (int i = 0; i < wordCount; ++i) remaining[i] = mask[i] & ~bins[choice.bin].mask[i];
      selected.push_back(choice);
      if (visit(remaining, size - choice.hits, next, slots - 1)) return true;
      selected.pop_back();
    }
    int promotion = static_cast<int>(active.size()) > slots ? active[slots].capacity : 2;
    return others + promotion >= size && visit(mask, size, next, slots);
  }
};

int main() {
  int points, slots, count;
  if (!(std::cin >> points >> slots >> count) || points <= 0 || points > 2048 ||
      slots < 0 || count < 0) throw std::runtime_error("invalid mask header");
  int words = (points + 63) / 64;
  CoverSearch search(words);
  for (int i = 0; i < count; ++i) {
    Group g;
    int m;
    if (!(std::cin >> g.prime >> m) || m < 1) throw std::runtime_error("invalid group");
    for (int j = 0; j < m; ++j) {
      Bin bin;
      std::cin >> bin.residue;
      for (int w = 0; w < words; ++w) std::cin >> std::hex >> bin.mask[w];
      if (!std::cin) throw std::runtime_error("incomplete mask");
      std::cin >> std::dec;
      g.bins.push_back(bin);
    }
    search.groups.push_back(std::move(g));
  }
  Mask full{};
  for (int j = 0; j < points; ++j) full[j/64] |= Word{1} << (j%64);
  std::vector<int> indices(count);
  std::iota(indices.begin(), indices.end(), 0);
  bool feasible = search.visit(full, points, indices, slots);
  std::cout << (feasible ? "RELAXED_COVER" : "UNSAT") << " points=" << points
            << " groups=" << count << " slots=" << slots
            << " nodes=" << search.nodes << " cuts=" << search.cuts << '\n';
  if (feasible) {
    for (const auto &c : search.selected) {
      const auto &g = search.groups[c.group];
      std::cout << "column " << g.prime << ' ' << g.bins[c.bin].residue << " hits " << c.hits << '\n';
    }
    std::cout << "uncovered";
    for (int j = 0; j < points; ++j) if (search.uncovered[j/64] & (Word{1} << (j%64))) std::cout << ' ' << j;
    std::cout << '\n';
  }
}
