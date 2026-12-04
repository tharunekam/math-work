#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <unordered_map>
#include <utility>
#include <vector>
using U=std::uint64_t;
struct Group {std::vector<std::pair<int,int>> charts,ratios;};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int chart=std::stoi(argv[1]),height=std::stoi(argv[2]);std::ofstream out(argv[3]);
 if(chart<2||height<chart||height>40000)return 2;
 std::vector<int> spf(2*height+1),sf(2*height+1,1);
 for(int i=2;i<=2*height;++i)if(!spf[i])for(int j=i;j<=2*height;j+=i)if(!spf[j])spf[j]=i;
 for(int i=2;i<=2*height;++i){int p=spf[i],n=i/p;sf[i]=(sf[n]%p==0?sf[n]/p:sf[n]*p);}
 auto area=[&](int m,int n){
  U a=U(sf[m])*sf[n],b=U(sf[n-m])*sf[n+m];
  // For coprime m,n the only common divisor between (n-m),(n+m) is a power of 2.
  if(sf[n-m]%2==0&&sf[n+m]%2==0)b/=4;
  return a*b;
 };
 std::unordered_map<U,Group> gs;
 for(int n=2;n<=chart;++n)for(int m=1;m<n;++m)if(std::gcd(m,n)==1)gs[area(m,n)].charts.push_back({m,n});
 std::uint64_t considered=0,selected=0;
 for(int n=2;n<=height;++n)for(int m=1;m<n;++m)if(std::gcd(m,n)==1){
  ++considered;auto it=gs.find(area(m,n));if(it!=gs.end()){it->second.ratios.push_back({m,n});++selected;}
 }
 std::vector<U> keys;for(auto& it:gs)keys.push_back(it.first);std::sort(keys.begin(),keys.end());
 for(auto k:keys){auto&g=gs[k];out<<k<<' '<<g.charts.size()<<' '<<g.ratios.size();
  for(auto p:g.charts)out<<' '<<p.first<<' '<<p.second;
  for(auto p:g.ratios)out<<' '<<p.first<<' '<<p.second;out<<'\n';}
 std::cout<<"chart-bound "<<chart<<" ratios-height "<<height<<" relevant-areas "<<keys.size()<<" primitive-triangles "<<considered<<" relevant-triangles "<<selected<<"\n";
}
