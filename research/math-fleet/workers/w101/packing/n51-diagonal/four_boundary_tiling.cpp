#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <stdexcept>
#include <vector>
using Mask = std::uint64_t;
struct Edge {
  Mask used, flips;
};
struct Tile {
  int x = 0, y = 0, w = 0, h = 0;
};
struct Search {
  int side, n, capInterior, capPerimeter;
  std::vector<int> label;
  std::vector<Tile> tile;
  std::vector<std::bitset<160>> grid;
  std::array<Edge, 4> edge;
  std::array<std::vector<int>, 4> move;
  std::array<int, 4> begin;
  std::vector<int> placed;
  Mask interior;
  bool cut = false;
  std::uint64_t nodes = 0, permutations = 0, geometries = 0, globalNodes = 0,
                globalPerimeters = 0, globalGeometries = 0;
  void init() {
    std::cin >> side >> n >> capPerimeter >> capInterior;
    if (n < 4 || n >= 63 || side > 160)
      throw std::runtime_error("bounds");
    label.resize(n);
    for (int &k : label)
      std::cin >> k;
    int a = 0;
    for (int k : label)
      a += k * (k + 1);
    if (a != side * side)
      throw std::runtime_error("area");
    tile.resize(n);
    grid.resize(side);
  }
  static bool cornerOK(Edge h, Edge v) {
    Mask both = h.used & v.used;
    return std::has_single_bit(both) && ((h.flips ^ v.flips) & both);
  }
  static int common(Edge a, Edge b) {
    return std::countr_zero(a.used & b.used);
  }
  void setDimensions(int i, bool flipped) {
    tile[i].w = label[i] + flipped;
    tile[i].h = 2 * label[i] + 1 - tile[i].w;
  }
  bool tryInsert(int i, int x, int y) {
    Tile &a = tile[i];
    if (x < 0 || y < 0 || x + a.w > side || y + a.h > side)
      return false;
    for (int j : placed) {
      const Tile &b = tile[j];
      if (x < b.x + b.w && b.x < x + a.w && y < b.y + b.h && b.y < y + a.h)
        return false;
    }
    a.x = x;
    a.y = y;
    placed.push_back(i);
    return true;
  }
  std::bitset<160> block(int x, int w) {
    std::bitset<160> q;
    for (int j = x; j < x + w; ++j)
      q.set(j);
    return q;
  }
  bool inside(Mask rem) {
    ++globalNodes;
    if (++nodes > unsigned(capInterior)) {
      cut = true;
      return false;
    }
    if (!rem)
      return true;
    int x = 0, y = 0;
    for (; y < side; ++y) {
      for (x = 0; x < side; ++x)
        if (!grid[y][x])
          break;
      if (x < side)
        break;
    }
    if (y == side)
      return false;
    int stop = x;
    while (stop < side && !grid[y][stop])
      ++stop;
    for (Mask bits = rem; bits; bits &= bits - 1) {
      Mask b = bits & -bits;
      const int i = std::countr_zero(b);
      for (int w = label[i]; w <= label[i] + (i + 1 < n); w++) {
        int h = 2 * label[i] + 1 - w;
        if (w > stop - x || h > side - y)
          continue;
        auto cells = block(x, w);
        bool fits = true;
        for (int t = y; t < y + h; t++)
          if ((grid[t] & cells).any()) {
            fits = false;
            break;
          }
        if (!fits)
          continue;
        tile[i] = {x, y, w, h};
        for (int t = y; t < y + h; t++)
          grid[t] |= cells;
        bool found = inside(rem ^ b);
        if (found)
          return true;
        for (int t = y; t < y + h; t++)
          grid[t] ^= cells;
        if (cut)
          return false;
      }
    }
    return false;
  }
  bool perimeter(int e, int pos, unsigned used) {
    if (e == 4) {
      ++geometries;
      ++globalGeometries;
      for (auto &r : grid)
        r.reset();
      for (int i : placed) {
        auto a = tile[i];
        auto span = block(a.x, a.w);
        for (int j = a.y; j < a.y + a.h; j++)
          grid[j] |= span;
      }
      return inside(interior);
    }
    ++globalPerimeters;
    if (++permutations > unsigned(capPerimeter)) {
      cut = true;
      return false;
    }
    auto &todo = move[e];
    if (used == (1u << todo.size()) - 1)
      return perimeter(e + 1, e == 3 ? 0 : begin[e + 1], 0);
    for (std::size_t j = 0; j < todo.size(); j++)
      if (!(used & (1u << j))) {
        int i = todo[j];
        auto a = tile[i];
        int x = e < 2 ? pos : (e == 2 ? 0 : side - a.w),
            y = e < 2 ? (e == 0 ? 0 : side - a.h) : pos;
        if (!tryInsert(i, x, y))
          continue;
        if (perimeter(e, pos + (e < 2 ? a.w : a.h), used | (1u << j)))
          return true;
        placed.pop_back();
        if (cut)
          return false;
      }
    return false;
  }
  std::uint64_t balanceFailures = 0;
  std::vector<int> edgeBalances(int e, int starting) const {
    std::vector<int> weights;
    for (int i : move[e])
      if ((e < 2 ? tile[i].w : tile[i].h) % 2)
        weights.push_back((label[i] + 1) / 2);
    const int number = weights.size(),
              positive = (number + (starting % 2 == 0)) / 2;
    std::vector<int> values;
    const int total = std::accumulate(weights.begin(), weights.end(), 0);
    for (unsigned bits = 0; bits < (1u << number); bits++)
      if (std::popcount(bits) == positive) {
        int chosen = 0;
        for (int i = 0; i < number; i++)
          if (bits & (1u << i))
            chosen += weights[i];
        values.push_back(2 * chosen - total);
      }
    std::sort(values.begin(), values.end());
    values.erase(std::unique(values.begin(), values.end()), values.end());
    return values;
  }
  bool stripeBalance(std::array<int, 4> corner) {
    int fixedX = 0, fixedY = 0;
    for (int e = 0; e < 4; e++)
      for (Mask v = edge[e].used; v; v &= v - 1) {
        int i = std::countr_zero(v);
        int q = (label[i] + 1) / 2;
        if (e < 2 && tile[i].h % 2)
          fixedY += (e == 0 ? q : -q);
        if (e >= 2 && tile[i].w % 2)
          fixedX += (e == 2 ? q : -q);
      }
    auto bottom = edgeBalances(0, tile[corner[0]].w),
         top = edgeBalances(1, tile[corner[2]].w);
    auto left = edgeBalances(2, tile[corner[0]].h),
         right = edgeBalances(3, tile[corner[1]].h);
    int total = 0;
    for (Mask v = interior; v; v &= v - 1)
      total += (label[std::countr_zero(v)] + 1) / 2;
    std::vector<bool> reachable(total + 1);
    reachable[0] = true;
    for (Mask v = interior; v; v &= v - 1) {
      int q = (label[std::countr_zero(v)] + 1) / 2;
      for (int a = total; a >= q; a--)
        if (reachable[a - q])
          reachable[a] = true;
    }
    auto signedPossible = [&](int z) {
      int t = total + z;
      return 0 <= t && t <= 2 * total && !(t % 2) && reachable[t / 2];
    };
    for (int xb : bottom)
      for (int xt : top) {
        int x = fixedX + xb + xt;
        for (int yl : left)
          for (int yr : right) {
            int y = fixedY + yl + yr;
            if (signedPossible(x + y) && signedPossible(x - y))
              return true;
          }
      }
    return false;
  }
  bool solve(Edge bottom, Edge top, Edge left, Edge right) {
    edge = {bottom, top, left, right};
    cut = false;
    nodes = permutations = geometries = 0;
    placed.clear();
    for (auto &v : move)
      v.clear();
    if ((bottom.used & top.used) || (left.used & right.used) ||
        !cornerOK(bottom, left) || !cornerOK(bottom, right) ||
        !cornerOK(top, left) || !cornerOK(top, right))
      throw std::runtime_error("invalid four boundaries");
    std::array<int, 4> corner = {common(bottom, left), common(bottom, right),
                                 common(top, left), common(top, right)};
    const Mask corners = (bottom.used | top.used) & (left.used | right.used);
    interior = ((Mask(1) << n) - 1) &
               ~(bottom.used | top.used | left.used | right.used);
    for (int e = 0; e < 4; e++)
      for (Mask v = edge[e].used; v; v &= v - 1) {
        Mask b = v & -v;
        int i = std::countr_zero(b);
        bool flip = edge[e].flips & b;
        setDimensions(i, e < 2 ? flip : !flip);
        if (!(corners & b))
          move[e].push_back(i);
      }
    if (!stripeBalance(corner)) {
      ++balanceFailures;
      return false;
    }
    for (int j = 0; j < 4; j++) {
      int i = corner[j];
      if (!tryInsert(i, (j % 2) ? side - tile[i].w : 0,
                     (j / 2) ? side - tile[i].h : 0))
        return false;
    }
    begin = {tile[corner[0]].w, tile[corner[2]].w, tile[corner[0]].h,
             tile[corner[1]].h};
    return perimeter(0, begin[0], 0);
  }
};
std::vector<Edge> readEdges(const char *p) {
  std::ifstream in(p, std::ios::binary);
  if (!in)
    throw std::runtime_error("missing edges");
  std::vector<Edge> v;
  Edge e;
  while (in.read(reinterpret_cast<char *>(&e), sizeof e))
    v.push_back(e);
  return v;
}
int main(int argc, char **argv) {
  if (argc != 5 && argc != 6)
    return 2;
  int cornerMin = argc == 6 ? std::stoi(argv[5]) : 0;
  Search s;
  s.init();
  auto h = readEdges(argv[1]), v = readEdges(argv[2]);
  int calls = std::stoi(argv[3]);
  std::mt19937_64 rng(std::stoull(argv[4]));
  std::uint64_t accepted = 0, capped = 0;
  int tested = 0;
  for (int i = 0; i < calls; i++) {
    int bi = rng() % h.size(), ti = rng() % h.size();
    if (bi == ti || (h[bi].used & h[ti].used))
      continue;
    std::vector<int> candidates;
    for (unsigned j = 0; j < v.size(); ++j)
      if (Search::cornerOK(h[bi], v[j]) && Search::cornerOK(h[ti], v[j]) &&
          s.label[Search::common(h[bi], v[j])] >= cornerMin &&
          s.label[Search::common(h[ti], v[j])] >= cornerMin)
        candidates.push_back(j);
    if (candidates.size() < 2)
      continue;
    std::shuffle(candidates.begin(), candidates.end(), rng);
    bool chosen = false;
    for (unsigned a = 0; a < candidates.size() && !chosen; a++)
      for (unsigned b = a + 1; b < candidates.size() && !chosen; b++) {
        int li = candidates[a], ri = candidates[b];
        if (v[li].used & v[ri].used)
          continue;
        chosen = true;
        ++accepted;
        bool success = s.solve(h[bi], h[ti], v[li], v[ri]);
        ++tested;
        capped += s.cut;
        if (success) {
          std::cout << "witness " << bi << " " << ti << " " << li << " " << ri
                    << "\n";
          for (int j = 0; j < s.n; j++) {
            auto t = s.tile[j];
            std::cout << s.label[j] << " " << t.x << " " << t.y << " " << t.w
                      << " " << t.h << "\n";
          }
          return 0;
        }
      }
  }
  std::cout << "draws " << calls << " feasible_edges " << accepted << " tested "
            << tested << " capped " << capped << " perimeter_nodes "
            << s.globalPerimeters << " realizable_perimeters "
            << s.globalGeometries << " stripe_rejections " << s.balanceFailures
            << " interior_nodes " << s.globalNodes << "\n";
}
