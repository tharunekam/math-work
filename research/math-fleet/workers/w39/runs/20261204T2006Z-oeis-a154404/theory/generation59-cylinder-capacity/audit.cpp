#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <fstream>
#include <numeric>
#include <set>
#include <vector>
using V=std::vector<int>;using H=std::array<int,10>;
std::ofstream sets("audit-sets.tsv");
void enumerate(std::set<V>&s,V&v,const std::vector<std::array<int,2>>&types,int d,int a,int e,int lo){
 if(int(v.size())==d){V w=v;std::sort(w.begin(),w.end());s.insert(w);return;}
 for(int i=lo;i<int(types.size());i++){auto [u,b]=types[i];if(u>a||b>e)continue;v.push_back(std::min(9,4*u+b));enumerate(s,v,types,d,a-u,e-b,i);v.pop_back();}
}
std::vector<V> profiles(int d,int a,int e){
 std::vector<std::array<int,2>>types;for(int u=0;u<=a;u++)for(int b=0;b<=e;b++)types.push_back({u,b});V w;std::set<V>s;enumerate(s,w,types,d,a,e,0);std::vector<V> r;
 for(const auto&x:s){bool dominated=false;for(const auto&y:s){if(x==y)continue;bool yes=true;for(int i=0;i<d;i++)if(x[i]>y[i]){yes=false;break;}if(yes){dominated=true;break;}}if(!dominated)r.push_back(x);}
 for(const auto&x:s){bool yes=false;for(const auto&y:r){bool le=true;for(int i=0;i<d;i++)if(x[i]>y[i]){le=false;break;}if(le){yes=true;break;}}assert(yes);}
 for(const auto&x:s){sets<<d<<" all";for(int t:x)sets<<'\t'<<t;sets<<'\n';}for(const auto&x:r){sets<<d<<" max";for(int t:x)sets<<'\t'<<t;sets<<'\n';}std::cout<<"profiles "<<d<<" "<<s.size()<<" maximal "<<r.size()<<'\n';return r;
}
H freq(const V&v){H h{};for(int x:v)h[x]++;return h;}
int remaining(const H&h,const H&z,int&base){
 std::array<int,6>dp;dp.fill(10000);dp[0]=0;base=0;
 for(int j=0;j<9;j++)if(h[j]){
  int f[4]{};for(int k=0;k<4;k++)for(int t=0;t<10;t++)if(j+4*k+t<9)f[k]+=z[t];base+=h[j]*f[0];
  std::array<int,6>cost;cost.fill(10000);
  // Enumerate allocations with one, two, or three extra hits. More than three cannot destroy more cells.
  for(int c=0;c<=1;c++)for(int b=0;b<=2;b++)for(int a=0;a<=5;a++)if(a+b+c<=h[j]&&a+2*b+3*c<=5){int used=a+2*b+3*c;cost[used]=std::min(cost[used],(h[j]-a-b-c)*f[0]+a*f[1]+b*f[2]+c*f[3]);}
  std::array<int,6>next;next.fill(10000);for(int k=0;k<=5;k++)for(int l=0;k+l<=5;l++)next[k+l]=std::min(next[k+l],dp[k]+cost[l]);dp=next;
 }
 return *std::min_element(dp.begin(),dp.end());
}
int main(){auto p=profiles(6,4,6),q=profiles(10,4,7),r=profiles(12,5,6);std::set<H> hists;for(const auto&x:p)for(const auto&y:q){H a=freq(x),b=freq(y),h{};for(int i=0;i<10;i++)for(int j=0;j<10;j++)h[std::min(9,i+j)]+=a[i]*b[j];hists.insert(h);}
 for(const auto&h:hists){sets<<"hist";for(int t:h)sets<<'\t'<<t;sets<<'\n';}sets.close();assert(sets.good());std::ofstream stream("audit-capacity.bin",std::ios::binary);std::cout<<"histograms "<<hists.size()<<'\n';long long checks=0;int best=721,raw=721;std::vector<H> z;for(const auto&v:r)z.push_back(freq(v));for(const auto&h:hists)for(const auto&w:z){int b;int g=remaining(h,w,b);for(int v:{b,g}){stream.put(char(v&255));stream.put(char(v>>8));}best=std::min(best,g);raw=std::min(raw,b);checks++;}
 std::cout<<"base minimum "<<raw<<" crude expanded minimum "<<raw-60<<"\nminimum "<<best<<" checks "<<checks<<'\n';stream.close();assert(stream.good()&&best==250&&raw==280&&checks==3702456);
}
