// For each first five points, tabulate the maximum first missing sum at each size.
// Input is the largest prefix size. Output uses ascending lexicographic order.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

struct Branch {
  std::array<int, 5> initial;
  std::array<int, 19> largest_gap{};
  std::array<std::uint64_t, 19> nodes{};
};

class Census {
  int limit;
  std::array<int, 19> points{};
  std::array<unsigned char, 1000> ordered{};
  std::vector<Branch> branches;

  void visit(int size, int gap, int branch) {
    while (ordered[gap] > 0) ++gap;
    if (size == 5) {
      Branch entry{};
      std::copy_n(points.begin(), 5, entry.initial.begin());
      branches.push_back(entry);
      branch = static_cast<int>(branches.size()) - 1;
    }
    if (size >= 5) {
      branches[branch].nodes[size]++;
      auto &best = branches[branch].largest_gap[size];
      best = std::max(best, gap);
    }
    if (size == limit) return;
    for (int x = size ? points[size-1] + 1 : 0; x <= gap; ++x) {
      if (ordered[x+x] >= 7) continue;
      int i = 0;
      while (i < size && ordered[x+points[i]] < 6) ++i;
      if (i != size) continue;
      for (int j = 0; j < size; ++j) ordered[x+points[j]] += 2;
      ++ordered[x+x];
      points[size] = x;
      visit(size+1, gap, branch);
      --ordered[x+x];
      for (int j = 0; j < size; ++j) ordered[x+points[j]] -= 2;
    }
  }

 public:
  explicit Census(int maximum_size) : limit(maximum_size) {}
  void run() {
    visit(0,0,-1);
    std::cout << "# initial prefix ; first missing upper bounds after sizes 5..limit ; node counts\n";
    for (const auto &entry : branches) {
      for (int x : entry.initial) std::cout << x << ' ';
      std::cout << ';';
      for(int i=5;i<=limit;++i) std::cout<<' '<<entry.largest_gap[i];
      std::cout << " ;";
      for(int i=5;i<=limit;++i) std::cout<<' '<<entry.nodes[i];
      std::cout << '\n';
    }
  }
};

int main(int argc, char **argv) {
  int limit = argc==2 ? std::atoi(argv[1]) : 15;
  if (limit<5 || limit>18) return 2;
  Census(limit).run();
}
