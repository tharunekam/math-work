#pragma once
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

bool prime(int n) {
  if (n < 2) return false;
  for (int d = 2; d*d <= n; ++d) if (n%d == 0) return false;
  return true;
}

class Exclusion {
  std::vector<int> available;
public:
  std::uint64_t nodes = 0;
  Exclusion(int w, int omitted, const std::set<int>& forced) {
    for (int p = 3; p < w; p += 2)
      if (p != omitted && !forced.count(p) && prime(p)) available.push_back(p);
  }

  bool impossible(const std::vector<int>& sites, unsigned i, int slots) {
    ++nodes;
    const int stock = static_cast<int>(sites.size());
    if (stock <= slots) return false;
    if (!slots || i == available.size()) return true;
    std::vector<int> others(slots, 1);
    std::vector<int> first;
    for (unsigned j = i; j < available.size(); ++j) {
      std::vector<int> incidence(available[j], 0);
      for (int n : sites) ++incidence[n % available[j]];
      if (j == i) first = std::move(incidence);
      else others.push_back(*std::max_element(incidence.begin(), incidence.end()));
    }
    std::sort(others.begin(), others.end(), std::greater<int>());
    int cap = std::accumulate(others.begin(), others.begin() + slots-1, 0);
    int absence = cap + others[slots-1];
    int largest = *std::max_element(first.begin(), first.end());
    if (std::max(absence, cap + largest) < stock) return true;
    if (absence >= stock && !impossible(sites, i+1, slots)) return false;
    for (unsigned r = 0; r < first.size(); ++r) {
      if (first[r] < 2 || first[r]+cap < stock) continue;
      std::vector<int> next;
      for (int t : sites) if (t % available[i] != static_cast<int>(r)) next.push_back(t);
      if (!impossible(next, i+1, slots-1)) return false;
    }
    return true;
  }
};

