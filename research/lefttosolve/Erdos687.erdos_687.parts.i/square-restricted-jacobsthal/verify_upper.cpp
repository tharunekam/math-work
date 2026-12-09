#include <algorithm>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Mask = std::bitset<1024>;

struct Row {
  int prime;
  std::vector<Mask> classes;
};

bool prime(int n) {
  if (n < 2) return false;
  for (int d = 2; d * d <= n; ++d)
    if (n % d == 0) return false;
  return true;
}

class SquareCover {
  std::vector<Row> rows;

public:
  std::uint64_t visited = 0;

  SquareCover(int width) {
    if (width >= 1024) throw std::runtime_error("width exceeds mask");
    for (int p = 2; p < width; ++p) {
      if (!prime(p)) continue;
      std::vector<bool> available(p);
      for (int s = 0; s < p; ++s) available[(p - s * s % p) % p] = true;
      Row row{p, {}};
      for (int r = 0; r < p; ++r) {
        if (!available[r]) continue;
        Mask sites;
        for (int j = (r == 0 ? p : r); j <= width; j += p) sites.set(j);
        if (sites.count() >= 2) row.classes.push_back(sites);
      }
      if (!row.classes.empty()) rows.push_back(row);
    }
  }

  bool covers(const Mask &left, const std::vector<int> &allowed, int slots) {
    ++visited;
    const int need = static_cast<int>(left.count());
    if (need <= slots) return true;
    if (!slots || allowed.empty()) return false;
    std::vector<int> bounds(allowed.size(), 1);
    for (size_t i = 0; i < allowed.size(); ++i)
      for (const Mask &choice : rows[allowed[i]].classes)
        bounds[i] = std::max(bounds[i], static_cast<int>((left & choice).count()));

    auto best = bounds;
    best.resize(best.size() + slots, 1);
    std::sort(best.begin(), best.end(), std::greater<int>());
    int upper = std::accumulate(best.begin(), best.begin() + slots, 0);
    if (upper < need) return false;
    // Choose the second among forced rows when possible. The JavaScript search
    // always used the next prime in its original increasing order.
    std::vector<size_t> forced;
    for (size_t i = 0; i < allowed.size(); ++i)
      if (bounds[i] > best[slots] && upper - bounds[i] + best[slots] < need)
        forced.push_back(i);
    size_t index = forced.size() >= 2 ? forced[1] :
      (forced.empty() ? std::max_element(bounds.begin(), bounds.end()) - bounds.begin() : forced[0]);
    const int row = allowed[index];
    auto next = allowed;
    next.erase(next.begin() + index);
    auto other = bounds;
    other.erase(other.begin() + index);
    other.resize(other.size() + slots, 1);
    std::sort(other.begin(), other.end(), std::greater<int>());
    const int rest = std::accumulate(other.begin(), other.begin() + slots - 1, 0);
    std::vector<std::pair<int,const Mask *>> useful;
    for (const auto &group : rows[row].classes) {
      int hits = static_cast<int>((left & group).count());
      if (hits >= 2 && hits + rest >= need) useful.push_back({hits, &group});
    }
    std::stable_sort(useful.begin(), useful.end(), [](const auto &a, const auto &b) {
      return a.first > b.first;
    });
    for (const auto &entry : useful)
      if (covers(left & ~*entry.second, next, slots - 1)) return true;
    return rest + other[slots-1] >= need && covers(left, next, slots);
  }

  bool test(int width, int rank) {
    std::vector<int> allowed(rows.size());
    std::iota(allowed.begin(), allowed.end(), 0);
    Mask left;
    for (int j = 1; j <= width; ++j) left.set(j);
    return covers(left, allowed, rank);
  }
};

int main() {
  int rank, upper;
  while (std::cin >> rank >> upper) {
    SquareCover instance(upper);
    if (instance.test(upper, rank)) {
      std::cerr << "unexpected cover " << rank << " " << upper << "\n";
      return 1;
    }
    std::cout << rank << " " << upper << " " << instance.visited << "\n";
  }
}
