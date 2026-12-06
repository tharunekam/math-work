#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

struct Pattern {
  int edgeCount, size, row, extension, address;
  std::array<unsigned, 21> neighbors{};
};
using Domains = std::array<unsigned, 21>;
using Mapping = std::array<int, 21>;
struct Match {
  const Pattern& small;
  const Pattern& large;
  unsigned long long calls = 0;
  unsigned limit;
  Mapping map{};

  bool search(Domains domains, unsigned unplaced) {
    if (!unplaced) return true;
    if (++calls > limit) return false;
    int choice = -1, best = 22;
    for (unsigned todo = unplaced; todo; todo &= todo - 1) {
      int i = std::countr_zero(todo);
      int count = std::popcount(domains[i]);
      if (count < best) { best = count; choice = i; }
    }
    if (!best) return false;
    auto remaining = unplaced & ~(1u << choice);
    for (auto options = domains[choice]; options; options &= options - 1) {
      auto image = std::countr_zero(options);
      unsigned bit = 1u << image;
      Domains next = domains;
      bool feasible = true;
      for (auto todo = remaining; todo; todo &= todo - 1) {
        int j = std::countr_zero(todo);
        next[j] &= ~bit;
        if (small.neighbors[choice] & (1u << j)) next[j] &= large.neighbors[image];
        if (!next[j]) { feasible = false; break; }
      }
      if (feasible) {
        map[choice] = image;
        if (search(next, remaining)) return true;
      }
    }
    return false;
  }

  bool run() {
    Domains domains{};
    for (int i = 0; i < small.size; ++i) {
      for (int j = 0; j < large.size; ++j) {
        if ((i < 2 || j < 2) && i != j) continue;
        if (std::popcount(small.neighbors[i]) <= std::popcount(large.neighbors[j]))
          domains[i] |= 1u << j;
      }
    }
    return search(domains, (1u << small.size) - 1);
  }
};

int main(int argc, char** argv) {
  unsigned limit = argc > 1 ? std::stoul(argv[1]) : 2500;
  std::vector<Pattern> kept;
  unsigned long long tested = 0, visits = 0;
  bool earlier = argc > 2 && std::string(argv[2]) == "earlier";
  char tag = 'G';
  for (Pattern p; (earlier ? bool(std::cin >> tag) : true) &&
       (std::cin >> p.edgeCount >> p.size >> p.row >> p.extension >> p.address);) {
    for (int i = 0; i < p.size; ++i) std::cin >> p.neighbors[i];
    if (tag == 'S') { kept.push_back(p); continue; }
    bool covered = false;
    for (auto& q : kept) {
      if (q.size > p.size || q.edgeCount > p.edgeCount) continue;
      Match candidate{q,p,0,limit};
      ++tested;
      bool hit = candidate.run();
      visits += candidate.calls;
      if (!hit) continue;
      std::cout << "C " << p.row << ' ' << p.extension << ' ' << q.row << ' ' << q.extension;
      for (int i = 0; i < q.size; ++i) std::cout << ' ' << candidate.map[i];
      std::cout << '\n';
      covered = true;
      break;
    }
    if (!covered) { if (!earlier) kept.push_back(p); std::cout << "R " << p.row << ' ' << p.extension << '\n'; }
  }
  std::cerr << "retained " << kept.size() << " pairs " << tested << " nodes " << visits << '\n';
}
