#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;

u64 power_mod(u64 a, u64 k, u64 m) {
  u64 answer = 1;
  while (k) {
    if (k & 1) answer = (u128{answer} * a) % m;
    a = (u128{a} * a) % m;
    k >>= 1;
  }
  return answer;
}

int main() {
  constexpr u64 limit = 509384817, span = 1 << 19;
  std::vector<u64> base;
  for (u64 n=3; n*n<=limit; n+=2) {
    bool prime=true;
    for (u64 p : base) {
      if (p*p>n) break;
      if (n%p==0) {prime=false;break;}
    }
    if (prime) base.push_back(n);
  }
  u64 count=1;
  std::vector<u64> hits;
  for (u64 low=3; low<=limit; low+=2*span) {
    const u64 high=std::min(limit+1,low+2*span);
    std::vector<unsigned char> marked((high-low+1)/2);
    for (u64 p: base) {
      if (p*p>=high) break;
      u64 j=std::max(p*p,((low+p-1)/p)*p);
      if (!(j&1)) j+=p;
      for (; j<high; j+=2*p) marked[(j-low)/2]=1;
    }
    for (u64 i=0; i<marked.size(); i++) {
      if (marked[i]) continue;
      const u64 p=low+2*i;
      count++;
      if (power_mod(10,p-1,p*p)==1) hits.push_back(p);
    }
  }
  std::cout << "limit " << limit << " primes " << count << " hits";
  for (auto p:hits) std::cout << " " << p;
  std::cout << "\n";
  if (hits!=std::vector<u64>{3,487,56598313}) return 1;
}
