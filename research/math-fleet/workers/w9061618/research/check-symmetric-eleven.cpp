// Exhaustively compare every one of the 11! row orders of a regular
// eleven-line child with the prefix-pruned original-order enumeration.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>

int main() {
  constexpr int n=11;
  std::array<int,n> masks={41,81,290,324,138,532,1048,672,1216,1792,7};
  std::array<std::array<int,3>,n> incidence{};
  for (int point=0;point<n;++point) {
    int used=0;
    for (int line=0;line<n;++line) {
      if (!(masks[line]&(1<<point))) continue;
      assert(used<3);
      incidence[point][used++]=line;
    }
    assert(used==3);
  }
  std::array<int,n> order, best, first;
  std::iota(order.begin(),order.end(),0);
  best.fill(1<<n);
  std::uint64_t visited=0;
  do {
    ++visited;
    std::array<int,n> bits{}, value{};
    for(int i=0;i<n;++i) bits[order[i]]=1<<i;
    for(int v=0;v<n;++v) {
      const auto &x=incidence[v];
      value[v]=bits[x[0]]|bits[x[1]]|bits[x[2]];
    }
    if(*std::min_element(value.begin(),value.end())>best[0]) continue;
    std::sort(value.begin(),value.end());
    if(value<best) {best=value;first=order;}
  } while (std::next_permutation(order.begin(),order.end()));
  assert(visited==39916800);
  std::cout<<"{\"orders\":"<<visited<<",\"key\":[";
  for(int i=0;i<n;++i) std::cout<<(i?",":"")<<best[i];
  std::cout<<"],\"order\":[";
  for(int i=0;i<n;++i) std::cout<<(i?",":"")<<masks[first[i]];
  std::cout<<"]}\n";
}
