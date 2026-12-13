// W39 generation 83. Independent full-target unary threshold counters, adapted from
// generation82 cover_full.cpp (blob 0052171fbd629e6b1e728f04a891bf9c664aae41).
// Exact fallback: first twelve prime bases, Sorenson-Webster Math. Comp. 86 (2017) 985-1003.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <tuple>
#include <vector>
using U=uint64_t;using W=__uint128_t;
constexpr int K=8;
U modpow(U a,U d,U n){U r=1;for(int i=63-__builtin_clzll(d);i>=0;--i){r=W(r)*r%n;if((d>>i)&1)r=W(r)*a%n;}return r;}
bool prime64(U n){if(n<2)return false;constexpr U bases[]={2,3,5,7,11,13,17,19,23,29,31,37};for(U b:bases){if(n==b)return true;if(n%b==0)return false;}unsigned e=__builtin_ctzll(n-1);U m=(n-1)>>e;for(U b:bases){U a=modpow(b,m,n);if(a==1||a==n-1)continue;unsigned i=1;while(i<e){a=W(a)*a%n;if(a==n-1)break;++i;}if(i==e)return false;}return true;}
int main(int argc,char**argv){
 assert(argc==4); const U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),hi=lo+N-1;
 assert(N&&N%64==0&&lo>H+3&&hi<341550071728321ULL);
 std::vector<U> f{0,1},c{1};while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);
 for(U t=0;c.back()<=hi;++t)c.push_back(W(c.back())*(4*t+2)/(t+2));
 std::vector<std::tuple<U,unsigned,unsigned>> a;
 for(unsigned s=2;s<f.size();++s)for(unsigned t=1;t<c.size();++t)if(f[s]+c[t]+3<=hi)a.emplace_back(f[s]+c[t],s,t);
 std::sort(a.begin(),a.end());a.erase(std::unique(a.begin(),a.end(),[](auto x,auto y){return std::get<0>(x)==std::get<0>(y);}),a.end());
 U R=0;while((R+1)*(R+1)<=hi)++R;std::vector<bool> comp(R+1);std::vector<U> primes;
 for(U p=2;p<=R;++p)if(!comp[p]){primes.push_back(p);if(p*p<=R)for(U k=p*p;k<=R;k+=p)comp[k]=true;}
 const U left=lo-H,M=N+H;std::vector<U> bits((M+63)/64+2,(left&1)?0x5555555555555555ULL:0xaaaaaaaaaaaaaaaaULL);
 for(U p:primes)if(p!=2){U k=std::max(p*p,left+(p-left%p)%p);if(!(k&1))k+=p;for(U j=k-left;j<M;j+=2*p)bits[j/64]&=~(1ULL<<(j%64));}
 struct Row{U m[K]={};};std::vector<Row> rows(N/64);std::vector<uint32_t> active(N/64);for(U j=0;j<active.size();++j)active[j]=j;
 U used=0;
 for(auto [h,s,t]:a){if(h>H)break;++used;U off=H-h,q=off/64,b=off%64;size_t k=0;
  for(U j:active){auto &r=rows[j];U x=bits[q+j]>>b;if(b)x|=bits[q+j+1]<<(64-b);for(int d=K-1;d>=1;--d)r.m[d]|=r.m[d-1]&x;r.m[0]|=x;if(r.m[K-1]!=~0ULL)active[k++]=j;}
  active.resize(k);
 }
 U hist[K+1]={},tests=0,low=0,zero=0;hist[K]=N;
 for(U j:active){const auto&r=rows[j];U x=~r.m[K-1];while(x){unsigned k=__builtin_ctzll(x);U n=lo+64*j+k;unsigned before=0;for(int d=0;d<K-1;++d)before+=(r.m[d]>>k)&1;++hist[before];--hist[K];unsigned count=before;std::vector<U> more;
  for(auto [h,s,t]:a){if(h<=H)continue;if(h+3>n)break;U p=n-h;if(!(p&1))continue;++tests;if(prime64(p)){assert(s>=2&&s<=n+1&&t>=1&&t<=n);more.push_back(p);if(++count==K)break;}}
  std::cout<<"survivor "<<n<<" "<<before<<" "<<count;for(U p:more)std::cout<<" "<<p;std::cout<<"\n";if(count<K)++low;if(!count)++zero;x&=x-1;}}
 std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<a.size()<<" "<<used<<" "<<primes.size();for(U v:hist)std::cout<<" "<<v;std::cout<<" "<<low<<" "<<zero<<"\n";
 std::cerr<<"fallback_tests "<<tests<<"\n";
 return zero?3:0;
}
