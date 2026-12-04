#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using U=uint64_t;
struct Mask { std::array<U,8> w{};
 int size() const {int n=0;for(U x:w)n+=std::popcount(x);return n;}
 void set(int i){w[i/64]|=U(1)<<(i%64);}
 Mask operator&(const Mask& b)const{Mask r;for(int i=0;i<8;i++)r.w[i]=w[i]&b.w[i];return r;}
 Mask operator-(const Mask& b)const{Mask r;for(int i=0;i<8;i++)r.w[i]=w[i]&~b.w[i];return r;}
};
struct Class {Mask m;int n;};
struct Prime {int q;std::vector<Class> cs;};
U nodes=0,cuts=0; int fallback=2;
bool cover(Mask active,int k,const std::vector<const Prime*>& ps){
 ++nodes;int n=active.size();if(n<=k*fallback)return true;if(k==0)return false;
 std::vector<const Prime*> live;std::vector<int> gains;int best=fallback;const Prime* pivot=nullptr;
 for(auto p:ps){int cap=fallback;for(auto& c:p->cs){if(c.n<=cap)break;cap=std::max(cap,(active&c.m).size());}
  if(cap>fallback){live.push_back(p);gains.push_back(cap-fallback);if(cap>best){best=cap;pivot=p;}}}
 if ((int)gains.size()>k) {
   std::nth_element(gains.begin(),gains.begin()+k,gains.end(),std::greater<int>());
   gains.resize(k);
 }
 int bound=k*fallback;for(int g:gains)bound+=g;
 if(bound<n){++cuts;return false;}
 live.erase(std::remove(live.begin(),live.end(),pivot),live.end());
 if(cover(active,k,live))return true;
 for(auto& c:pivot->cs)if((active&c.m).size()>fallback&&cover(active-c.m,k-1,live))return true;
 return false;
}
int main(int argc,char**argv){if(argc!=6)return 2; fallback=atoi(argv[5]); if(fallback<1||fallback>32)return 2;int limit=atoi(argv[1]),parity=atoi(argv[2]),k=atoi(argv[3]),count=atoi(argv[4]);if(limit<10||limit>1000000000||parity<0||parity>1||count<1||count>512||k<0||k>count)return 2;
 std::vector<long long> fib{1,2};while(fib.back()<limit)fib.push_back(fib.back()+fib[fib.size()-2]);
 std::vector<int>a;for(auto s:fib)for(auto t:fib){long long z=s+t*t;if(z<=limit&&((s|t)&1)&&z%2!=parity)a.push_back(z);}
 std::sort(a.begin(),a.end());a.erase(std::unique(a.begin(),a.end()),a.end());if(a.size()>count)a.resize(count);if(a.empty())return 2;
 int width=a.back()-a.front();std::vector<int> trial;for(int p=2;1LL*p*p<=width;p++){bool ok=true;for(int q:trial){if(q*q>p)break;if(p%q==0){ok=false;break;}}if(ok)trial.push_back(p);}
 std::set<int> diffs,qs;for(int i=0;i<(int)a.size();i++)for(int j=0;j<i;j++)diffs.insert(a[i]-a[j]);
 for(int d:diffs){for(int q:trial){if(1LL*q*q>d)break;if(d%q==0){if(q!=2)qs.insert(q);do{d/=q;}while(d%q==0);}}if(d>2)qs.insert(d);}
 std::vector<Prime> all;for(int q:qs){std::map<int,Mask> parts;for(int i=0;i<(int)a.size();i++)parts[a[i]%q].set(i);Prime p{q,{}};for(auto&[r,m]:parts){int n=m.size();if(n>fallback)p.cs.push_back({m,n});}if(!p.cs.empty()){std::sort(p.cs.begin(),p.cs.end(),[](auto&x,auto&y){return x.n>y.n;});all.push_back(std::move(p));}}
 Mask full;for(int i=0;i<(int)a.size();i++)full.set(i);std::vector<const Prime*>ps;for(auto&p:all)ps.push_back(&p);
 bool ans=cover(full,k,ps);std::cout<<"{\"limit\":"<<limit<<",\"parity\":"<<parity<<",\"budget\":"<<k<<",\"fallback\":"<<fallback<<",\"shift_count\":"<<a.size()<<",\"largest_shift\":"<<a.back()<<",\"colliding_primes\":"<<qs.size()<<",\"retained_primes\":"<<ps.size()<<",\"feasible\":"<<(ans?"true":"false")<<",\"nodes\":"<<nodes<<",\"cuts\":"<<cuts<<"}\n";
}
