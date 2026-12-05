// Enumerate independent, closed simplex-boundary columns on at most 16 facets.
// Compile with g++ -O3 -std=c++20. Arguments: facet cardinality and size cap.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Face = std::uint32_t;
using Support = std::uint64_t;

class CompletionSearch {
 public:
  CompletionSearch(int size, int bound) : size_(size), bound_(bound) {}

  bool run() {
    // A binary-independent closed family has an odd ridge of degree at least 3.
    Face common = (Face{1} << (size_ - 1)) - 1;
    for (int i = 0; i < 3; i++) {
      Face facet = common | (Face{1} << (size_ - 1 + i));
      facets_.push_back(facet);
      update_ridges(facet, 1);
    }
    visit(size_ + 2);
    std::cout << "facet-size " << size_ << " cap " << bound_
              << " solutions " << solutions_ << " visited";
    for (int i = 3; i <= bound_; i++) std::cout << " " << visits_[i];
    std::cout << "\n";
    return solutions_ == 0;
  }

 private:
  int size_, bound_;
  std::vector<Face> facets_;
  std::map<Face, int> multiplicity_;
  std::array<std::uint64_t, 17> visits_{};
  std::uint64_t solutions_ = 0;

  static std::vector<Face> ridges(Face f) {
    std::vector<Face> result;
    for (Face b = f; b; b &= b - 1) result.push_back(f ^ (b & -b));
    return result;
  }

  void update_ridges(Face f, int delta) {
    for (Face r : ridges(f)) {
      int count = multiplicity_[r] += delta;
      if (count == 0) multiplicity_.erase(r);
    }
  }

  bool selected(Face f) const {
    return std::binary_search(facets_.begin(), facets_.end(), f);
  }

  bool independent() const {
    std::map<Face, Face> boundary_rows;
    for (std::size_t i = 0; i < facets_.size(); i++)
      for (Face r : ridges(facets_[i])) boundary_rows[r] |= Face{1} << i;
    std::array<Face, 16> pivots{};
    std::size_t rank = 0;
    for (auto [r, row] : boundary_rows) {
      while (row) {
        int i = std::countr_zero(row);
        if (!pivots[i]) {
          pivots[i] = row;
          rank++;
          break;
        }
        row ^= pivots[i];
      }
    }
    return rank == facets_.size();
  }

  bool can_cover(const std::vector<Face>& free, int remaining) const {
    const int count = static_cast<int>(free.size());
    if (count <= remaining) return true;
    if (count > size_ * remaining) return false;
    if (count >= 62) return true;  // Skip optional pruning on large frontiers.

    // A filler hitting two free ridges must be their union. All singletons
    // are permitted here, even if a particular ground could not realize one.
    std::map<Face, Support> groups;
    for (int i = 0; i < count; i++) {
      for (int j = 0; j < i; j++) {
        Face f = free[i] | free[j];
        if (std::popcount(f) == size_)
          groups[f] |= (Support{1} << i) | (Support{1} << j);
      }
    }
    std::array<std::vector<Support>, 62> incident;
    for (auto [f, group] : groups) {
      if (selected(f)) continue;
      for (Support b = group; b; b &= b - 1)
        incident[std::countr_zero(b)].push_back(group);
    }
    auto cover = [&](auto&& recurse, Support mask, int budget) -> bool {
      int n = std::popcount(mask);
      if (n <= budget) return true;
      if (!budget || n > budget * size_) return false;
      int fewest = 1000, chosen = -1, largest = 1;
      for (Support b = mask; b; b &= b - 1) {
        int i = std::countr_zero(b), options = 0;
        for (Support group : incident[i]) {
          int hits = std::popcount(group & mask);
          if (hits >= 2) {
            options++;
            largest = std::max(largest, hits);
          }
        }
        if (options < fewest) {
          fewest = options;
          chosen = i;
        }
      }
      if (n > budget * largest) return false;
      for (Support group : incident[chosen])
        if (std::popcount(group & mask) >= 2 &&
            recurse(recurse, mask & ~group, budget - 1)) return true;
      return recurse(recurse, mask & ~(Support{1} << chosen), budget - 1);
    };
    return cover(cover, (Support{1} << count) - 1, remaining);
  }

  void visit(int vertices) {
    const int used = static_cast<int>(facets_.size());
    const int left = bound_ - used;
    visits_[used]++;
    std::vector<Face> free;
    for (auto [r, degree] : multiplicity_)
      if (degree == 1) free.push_back(r);
    if (free.empty()) {
      solutions_++;
      std::cerr << "closed independent family";
      for (Face f : facets_) std::cerr << " " << f;
      std::cerr << "\n";
      return;
    }
    if (!left) return;
    for (Face f : facets_) {
      int needed = 0;
      for (Face r : ridges(f)) needed += multiplicity_.at(r) == 1;
      if (needed > left) return;  // Two different facets intersect in ≤1 ridge.
    }
    if (!can_cover(free, left)) return;

    Face ridge = free.front();
    int best = -1;
    for (Face r : free) {
      int pairs = 0;
      for (Face q : free)
        if (r != q && std::popcount(r | q) == size_ && !selected(r | q)) pairs++;
      if (pairs > best) {
        best = pairs;
        ridge = r;
      }
    }
    // The single new label represents every vertex outside the current union.
    for (int v = 0; v <= vertices; v++) {
      Face f = ridge | (Face{1} << v);
      if (f == ridge || selected(f)) continue;
      facets_.insert(std::lower_bound(facets_.begin(), facets_.end(), f), f);
      update_ridges(f, 1);
      if (independent()) visit(vertices + (v == vertices));
      update_ridges(f, -1);
      facets_.erase(std::lower_bound(facets_.begin(), facets_.end(), f));
    }
  }
};

int main(int argc, char** argv) {
  if (argc != 3) return 2;
  int size = std::atoi(argv[1]), bound = std::atoi(argv[2]);
  if (size < 3 || size > 9 || bound < 3 || bound > 16) return 2;
  return CompletionSearch(size, bound).run() ? 0 : 1;
}
