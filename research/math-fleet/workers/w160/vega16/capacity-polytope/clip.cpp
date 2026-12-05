// Intersect a normalized simplex with homogeneous halfspaces using exact edge clipping.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using Vec = std::array<int, 16>;
using Incidence = std::uint64_t;

std::int64_t inner(const Vec& a, const Vec& b) {
  return std::inner_product(a.begin(), a.end(), b.begin(), std::int64_t(0));
}

int main() {
  int n, count;
  if (!(std::cin >> n >> count) || n != 16 || count < n || count > 63) return 1;
  std::vector<Vec> constraints(count);
  for (auto& h : constraints) for (int& x : h) if (!(std::cin >> x)) return 2;
  std::vector<Vec> points(n);
  for (int i = 0; i < n; ++i) {
    points[i][i] = 1;
    if (points[i] != constraints[i]) return 3;
  }
  for (int cut = n; cut < count; ++cut) {
    const std::size_t size = points.size();
    std::vector<Incidence> active(size);
    std::vector<std::vector<int>> onFace(cut);
    std::vector<std::int64_t> value(size);
    std::vector<int> positive, negative;
    std::set<Vec> kept;
    for (std::size_t k = 0; k < size; ++k) {
      for (int f = 0; f < cut; ++f) {
        const std::int64_t d = inner(constraints[f],points[k]);
        if (d < 0) return 4;
        if (!d) {
          active[k] |= Incidence(1) << f;
          onFace[f].push_back(k);
        }
      }
      value[k] = inner(constraints[cut],points[k]);
      if (value[k] >= 0) kept.insert(points[k]);
      if (value[k] > 0) positive.push_back(k);
      if (value[k] < 0) negative.push_back(k);
    }
    std::vector<int> faceOrder(cut);
    std::iota(faceOrder.begin(),faceOrder.end(),0);
    std::sort(faceOrder.begin(),faceOrder.end(),[&](int i,int j) {
      return onFace[i].size() < onFace[j].size();
    });
    int edges = 0;
    for (int i : positive) for (int j : negative) {
      const Incidence common = active[i] & active[j];
      if (std::popcount(common) < n-2) continue;
      // The smallest face containing i,j is the intersection of their common
      // tight constraints. Exactly two vertices in that face characterize an edge.
      int first = -1;
      for (int f : faceOrder) if (common & (Incidence(1) << f)) { first = f; break; }
      if (first < 0) return 5;
      const bool third = std::any_of(onFace[first].begin(),onFace[first].end(),[&](int k) {
        return k != i && k != j && (active[k] & common) == common;
      });
      if (third) continue;
      ++edges;
      Vec p{};
      int factor = 0;
      for (int k = 0; k < n; ++k) {
        const std::int64_t v = std::int64_t(value[i])*points[j][k] -
                               std::int64_t(value[j])*points[i][k];
        if (v < 0 || v > 100000000) return 6;
        p[k] = v;
        factor = std::gcd(factor,p[k]);
      }
      if (!factor) return 7;
      for (int& x : p) x /= factor;
      kept.insert(p);
    }
    points.assign(kept.begin(),kept.end());
    std::cerr << cut+1 << ' ' << points.size() << ' ' << positive.size() << ' '
              << negative.size() << ' ' << edges << '\n';
  }
  for (const Vec& p : points) {
    for (int k = 0; k < n; ++k) std::cout << (k ? " " : "") << p[k];
    std::cout << '\n';
  }
}
