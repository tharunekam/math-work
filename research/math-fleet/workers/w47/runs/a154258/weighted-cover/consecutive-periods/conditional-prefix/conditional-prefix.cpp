// Compile with g++ -O3 -std=c++20; run in the coordinate-grid output directory.
#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace {
constexpr int fields = 21;
constexpr int points = 262144;
constexpr int signatures = 483;
using Index = uint32_t;
using Cells = std::vector<Index>;

struct ConditionalBound {
  const std::vector<Cells>& grid;
  std::vector<std::vector<unsigned>>& hist;
  int target;
  int nodes = 0;
  int minimumLeaf = std::numeric_limits<int>::max();

  bool certify(int field, const Cells& cells) {
    ++nodes;
    int marginalLoss = 0;
    std::vector<std::pair<int, unsigned>> choices;
    for (int j = field; j < fields; ++j) {
      auto& counts = hist[j];
      std::fill(counts.begin(), counts.end(), 0);
      unsigned maximum = 0;
      for (Index i : cells) maximum = std::max(maximum, ++counts[grid[j][i]]);
      marginalLoss += static_cast<int>(maximum);
      if (j == field) {
        for (unsigned residue = 0; residue < counts.size(); ++residue) {
          if (counts[residue]) choices.emplace_back(counts[residue], residue);
        }
      }
    }
    int immediate = static_cast<int>(cells.size()) - marginalLoss;
    if (immediate >= target) {
      minimumLeaf = std::min(minimumLeaf, immediate);
      return true;
    }
    if (field >= 8 || nodes >= 3000 || choices.empty()) return false;
    std::sort(choices.rbegin(), choices.rend());
    const int otherLoss = marginalLoss - choices[0].first;
    for (auto [count, residue] : choices) {
      int bound = static_cast<int>(cells.size()) - count - otherLoss;
      if (bound >= target) {
        minimumLeaf = std::min(minimumLeaf, bound);
        break;  // The remaining choices remove no more cells.
      }
      Cells next;
      next.reserve(cells.size()-count);
      for (Index i : cells) if (grid[field][i] != residue) next.push_back(i);
      if (!certify(field+1, next)) return false;
    }
    // Choosing a residue absent on all these cells deletes nothing, so it is
    // dominated by any of the listed choices for this field.
    return true;
  }
};
}

int main(int argc, char** argv) {
  if (argc != 2) return 2;
  int parity = std::stoi(argv[1]);
  if (parity < 0 || parity > 1) return 2;
  const std::string prefix = "p-" + std::to_string(parity) + "-";
  std::ifstream meta(prefix+"meta.txt");
  std::vector<std::vector<unsigned>> hist(fields);
  for (auto& h : hist) {
    unsigned size = 0;
    if (!(meta >> size) || size == 0 || size > points) return 3;
    h.resize(size);
  }
  std::vector<int> targets(signatures);
  for (int& target : targets) if (!(meta >> target)) return 3;
  std::vector<Cells> grid(fields, Cells(points));
  for (int j = 0; j < fields; ++j) {
    std::ifstream f(prefix+std::to_string(j)+".bin", std::ios::binary);
    if (!f.read(reinterpret_cast<char*>(grid[j].data()), points*sizeof(Index))) return 4;
    for (Index v : grid[j]) if (v >= hist[j].size()) return 4;
  }
  for (int sig = 0; sig < signatures; ++sig) {
    Cells cells;
    for (int i=0; i<points; ++i) {
      if (grid[0][i] != unsigned(sig%3) && grid[1][i] != unsigned(sig/3%7) &&
          grid[2][i] != unsigned(sig/21)) cells.push_back(i);
    }
    ConditionalBound bound{grid,hist,targets[sig]};
    if (!bound.certify(3,cells)) {
      std::cerr << "unproved parity " << parity << ", signature " << sig << '\n';
      return 5;
    }
    std::cout << parity << ' ' << sig << ' ' << targets[sig] << ' '
              << bound.minimumLeaf << ' ' << bound.nodes << '\n';
  }
}
