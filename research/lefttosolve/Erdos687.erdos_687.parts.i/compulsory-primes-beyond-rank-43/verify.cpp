#include <algorithm>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <numeric>
#include <set>
#include <stdexcept>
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

int main(int argc, char** argv) {
  std::ofstream phase_counts;
  if (argc > 1) {
    phase_counts.open(argv[1]);
    if (!phase_counts) return 1;
  }
  for (int k = 44; k <= 54; ++k) {
    int stated, m; if (!(std::cin >> stated >> m) || stated != k) return 1;
    std::vector<bool> cover(m+1);
    std::set<int> labels;
    for (int s=1; s<k; ++s) {
      int p,r; std::cin >> p >> r;
      if (!prime(p) || p==2 || r<0 || r>=p || !labels.insert(p).second) return 1;
      for (int t=r?r:p; t<=m; t+=p) cover[t]=true;
    }
    if (std::find(cover.begin()+1,cover.end(),false)!=cover.end()) return 1;
    std::set<int> known;
    for (int missing : {2,3,5,7,11,13,17}) {
      if (missing==13 && k>46) continue;
      if (missing==17 && k!=44) continue;
      int w = missing==2 ? 2*m+1 : m, slots = missing==2 ? k : k-1;
      std::set<int> force=known;
      force.erase(2);
      int period=1;
      for (int p : force) period*=p;
      Exclusion search(w,missing,force);
      for (int a=0; a<period; ++a) {
        std::vector<int> left;
        for (int t=1; t<=w; ++t)
          if (std::gcd(a+t,period)==1) left.push_back(t);
        const auto before = search.nodes;
        if (!search.impossible(left,0,slots-static_cast<int>(force.size()))) {
          std::cerr<<"surviving permutation "<<k<<" "<<missing<<" "<<a<<"\n";
          return 1;
        }
        if (phase_counts.is_open())
          phase_counts << k << " " << missing << " " << a << " " << search.nodes-before << "\n";
      }
      std::cout<<k<<" "<<missing<<" "<<w<<" "<<period<<" "<<search.nodes<<"\n";
      known.insert(missing);
    }
  }
}
