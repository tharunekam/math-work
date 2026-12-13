// W39 g84: independent full-target prime bitmap and exact census of uncovered targets.
// Adapted from g83 unary.cpp; first twelve prime bases, Sorenson--Webster (2017).
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using U=uint64_t;using W=__uint128_t;
U powmod(U a,U d,U n){U r=1;for(int i=63-__builtin_clzll(d);i>=0;--i){r=W(r)*r%n;if((d>>i)&1)r=W(r)*a%n;}return r;}
bool prime64(U n){if(n<2)return false;constexpr U bs[]={2,3,5,7,11,13,17,19,23,29,31,37};for(U b:bs){if(n==b)return true;if(n%b==0)return false;}unsigned e=__builtin_ctzll(n-1);U m=(n-1)>>e;for(U b:bs){U a=powmod(b,m,n);if(a==1||a==n-1)continue;unsigned i=1;while(i<e){a=W(a)*a%n;if(a==n-1)break;++i;}if(i==e)return false;}return true;}
int main(int argc,char**argv){assert(argc==4);const U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),hi=lo+N-1;assert(N&&N%128==0&&lo>H+3&&hi<341550071728321ULL);
 std::vector<U> f{0,1},c{1};while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);for(U t=0;c.back()<=hi;++t)c.push_back(W(c.back())*(4*t+2)/(t+2));
 std::vector<U> raw;for(unsigned s=2;s<f.size();++s)for(unsigned t=1;t<c.size();++t)if(f[s]+c[t]+3<=hi)raw.push_back(f[s]+c[t]);std::sort(raw.begin(),raw.end());std::vector<std::pair<U,U>> shifts;for(U h:raw){if(!shifts.empty()&&shifts.back().first==h)++shifts.back().second;else shifts.push_back({h,1});}
 U R=0;while((R+1)*(R+1)<=hi)++R;std::vector<bool> composite(R+1);std::vector<U> primes;for(U p=2;p<=R;++p)if(!composite[p]){primes.push_back(p);if(p*p<=R)for(U k=p*p;k<=R;k+=p)composite[k]=true;}
 const U left=lo-H,M=N+H;std::vector<U> bits((M+63)/64+2,(left&1)?0x5555555555555555ULL:0xaaaaaaaaaaaaaaaaULL);
 for(U p:primes)if(p!=2){U k=std::max(p*p,left+(p-left%p)%p);if(!(k&1))k+=p;for(U j=k-left;j<M;j+=2*p)bits[j/64]&=~(1ULL<<(j%64));}
 std::vector<U> covered(N/64);std::vector<uint32_t> active(N/64);for(U j=0;j<active.size();++j)active[j]=j;U prefix=0;
 for(auto [h,m]:shifts){if(h>H)break;++prefix;U off=H-h,q=off/64,b=off%64;size_t k=0;for(U j:active){U x=bits[q+j]>>b;if(b)x|=bits[q+j+1]<<(64-b);covered[j]|=x;if(covered[j]!=~0ULL)active[k++]=j;}active.resize(k);}
 U candidates=0,tests=0,zero=0,minimum=~0ULL,occ=0,indexed=0;
 for(U j:active){U x=~covered[j];while(x){unsigned k=__builtin_ctzll(x);U n=lo+64*j+k,count=0,ix=0;std::vector<U> ps;for(auto [h,m]:shifts){if(h+3>n)break;U p=n-h;if(!(p&1))continue;++tests;if(prime64(p)){assert(h>H);++count;ix+=m;ps.push_back(p);}}std::cout<<"candidate "<<n<<" "<<count<<" "<<ix;for(U p:ps)std::cout<<" "<<p;std::cout<<"\n";++candidates;minimum=std::min(minimum,count);zero+=!count;occ+=count;indexed+=ix;x&=x-1;}}
 std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<shifts.size()<<" "<<prefix<<" "<<primes.size()<<" "<<candidates<<" "<<tests<<" "<<zero<<" "<<(candidates?minimum:0)<<" "<<occ<<" "<<indexed<<"\n";return zero?3:0;}
