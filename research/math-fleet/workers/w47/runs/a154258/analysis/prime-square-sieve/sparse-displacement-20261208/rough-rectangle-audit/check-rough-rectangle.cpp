#include <algorithm>
#include <cstdint>
#include <iostream>
#include <string>
#include <utility>
#include <vector>
int main() {
  int cases;
  if (!(std::cin >> cases)) return 1;
  const std::vector<int> cuts = {31,257,1009,4093,16381,65521};
  const int bound = cuts.back();
  std::vector<bool> composite(bound+1,false);
  std::vector<int> primes;
  for (int k=2;k<=bound;++k) {
    if (composite[k]) continue;
    primes.push_back(k);
    if (k<=bound/k) for (int j=k*k;j<=bound;j+=k) composite[j]=true;
  }
  for (int c=0;c<cases;++c) {
    int id,s0,s1,t0,t1,n;
    std::string root;
    std::cin>>id>>root>>s0>>s1>>t0>>t1>>n;
    std::vector<int> i(n),j(n),overlap(n);
    int maxidx=std::max(s1,t1);
    for(int k=0;k<n;++k) {
      std::cin>>i[k]>>j[k]>>overlap[k];
      maxidx=std::max(maxidx,std::max(i[k],j[k]));
    }
    const int width=(s1-s0+1)*(t1-t0+1);
    std::vector<uint16_t> least(n*width,0);
    std::vector<int> f(maxidx+1),next(n);
    for(int q:primes) {
      f[0]=0; f[1]=1;
      for(int k=2;k<=maxidx;++k) f[k]=(f[k-1]+f[k-2])%q;
      uint64_t m=0;
      for(char ch:root) m=(m*10+ch-'0')%q;
      std::vector<int> heads(q,-1);
      for(int k=0;k<n;++k) {
        const auto target=(m*m+f[i[k]]+uint64_t(f[j[k]])*f[j[k]])%q;
        next[k]=heads[target];
        heads[target]=k;
      }
      int a=0;
      for(int s=s0;s<=s1;++s) for(int t=t0;t<=t1;++t,++a) {
        const auto value=(f[s]+uint64_t(f[t])*f[t])%q;
        for(int k=heads[value];k>=0;k=next[k]) if(!least[k*width+a]) least[k*width+a]=q;
      }
    }
    for(int k=0;k<n;++k) {
      std::vector<int> counts(cuts.size(),0);
      int a=0;
      for(int s=s0;s<=s1;++s) for(int t=t0;t<=t1;++t,++a) {
        if (a==overlap[k] || (s%3==0&&t%3==0)) continue;
        const auto factor=least[k*width+a];
        for(std::size_t l=0;l<cuts.size();++l) if(!factor||factor>cuts[l]) ++counts[l];
      }
      std::cout<<id<<' '<<i[k]<<' '<<j[k];
      for(int v:counts) std::cout<<' '<<v;
      std::cout<<'\n';
    }
  }
  return std::cin.good()||std::cin.eof()?0:1;
}
