// Enumerate exact-k red subsets, in increasing order, subject to original progression rows.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

struct IntervalBound {
  int reds;
  int width;
};

class Census {
 public:
  Census(int width, int population, std::uint64_t limit)
      : n(width), k(population), node_limit(limit), unhit_endings(n),
        forbidden(n), row_members(n) {
    for (int stride = 1; 16 * stride < n; ++stride) {
      for (int start = 0; start + 16 * stride < n; ++start) {
        int row = static_cast<int>(endpoints.size());
        int end = start + 16 * stride;
        endpoints.push_back(end);
        ++unhit_endings[end];
        for (int j = 0; j < 17; ++j) row_members[start + j * stride].push_back(row);
      }
    }
    row_hits.resize(endpoints.size());
    missing = static_cast<int>(endpoints.size());
    const std::vector<IntervalBound> weaker{{1,17},{2,34},{3,51},{4,62},{5,73},{6,85},{8,102}};
    for (auto bound : std::getenv("W117_EXACT_UNIFORM_ONLY") ? weaker : all_bounds)
      if (bound.reds <= k && bound.width <= n) bounds.push_back(bound);
  }

  void run() {
    visit(-1, 0);
    std::cerr << "width=" << n << " red=" << k << " nodes=" << nodes
              << " models=" << models << " complete=" << !stopped << '\n';
    if (stopped) throw std::runtime_error("node limit was reached");
  }

 private:
  const std::vector<IntervalBound> all_bounds{
      {1,17},{2,34},{3,51},{4,62},{5,69},{6,83},{7,93},{8,102},{9,115},
      {10,124},{11,133},{12,140}};
  int n, k, missing;
  std::uint64_t node_limit, nodes = 0, models = 0;
  bool stopped = false;
  std::vector<int> points, endpoints, row_hits, unhit_endings, forbidden;
  std::vector<std::vector<int>> row_members;
  std::vector<IntervalBound> bounds;

  void choose(int point) {
    for (int row : row_members[point]) {
      if (row_hits[row]++ == 0) {--missing; --unhit_endings[endpoints[row]];}
    }
    for (int previous : points) {
      int third = 2 * point - previous;
      if (third < n) ++forbidden[third];
    }
    points.push_back(point);
  }

  void undo(int point) {
    points.pop_back();
    for (int previous : points) {
      int third = 2 * point - previous;
      if (third < n) --forbidden[third];
    }
    for (int row : row_members[point]) {
      if (--row_hits[row] == 0) {++missing; ++unhit_endings[endpoints[row]];}
    }
  }

  void visit(int previous, int first_end) {
    if (++nodes > node_limit) {stopped = true; return;}
    int rank = static_cast<int>(points.size());
    if (rank == k) {
      if (missing == 0) {
        ++models;
        for (int p : points) std::cout << p << ' ';
        std::cout << '\n';
      }
      return;
    }
    while (first_end < n && unhit_endings[first_end] == 0) ++first_end;
    int low = std::max(previous + 1, n - 17 * (k - rank));
    int high = std::min({first_end, n - 1, previous + 17});
    for (auto [reds, width] : bounds) {
      int earlier = rank - reds;
      if (earlier >= -1) high = std::min(high, (earlier == -1 ? -1 : points[earlier]) + width);
      if (k - rank == reds) low = std::max(low, n - width);
    }
    for (int p = low; p <= high && !stopped; ++p) {
      if (forbidden[p] != 0 || p==n-1) continue;
      choose(p);
      visit(p, first_end);
      undo(p);
    }
  }
};

int main(int argc, char** argv) {
  if (argc < 3 || argc > 4) return 2;
  int width = std::stoi(argv[1]), population = std::stoi(argv[2]);
  if (width < 17 || population < 1) return 2;
  std::uint64_t limit = argc == 4 ? std::stoull(argv[3]) : 300000000ULL;
  try {Census(width, population, limit).run();}
  catch (const std::exception& error) {std::cerr << error.what() << '\n'; return 3;}
}
