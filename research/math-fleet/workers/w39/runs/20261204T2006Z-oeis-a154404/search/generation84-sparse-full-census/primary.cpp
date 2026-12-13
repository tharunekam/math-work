// W39 g84: odd-only segmented exact prime sieve and sparse uncovered-target census.
// Registered shift inventory: s>=2, t>=1. Adapted from g83 binary.cpp.
// Fallback first seven prime bases, Jiang--Deng (2014), n<341550071728321.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t; using W=__uint128_t;
U power(U a,U e,U n){U z=1;for(;e;e>>=1,a=W(a)*a%n)if(e&1)z=W(z)*a%n;return z;}
bool prime(U n){assert(n<341550071728321ULL);if(n<2)return false;for(U a:{2,3,5,7,11,13,17}){if(n==a)return true;if(n%a==0)return false;}U d=n-1;unsigned s=0;while(!(d&1)){d>>=1;++s;}for(U a:{2,3,5,7,11,13,17}){U x=power(a,d,n);if(x==1||x==n-1)continue;bool pass=false;for(unsigned r=1;r<s;++r){x=W(x)*x%n;if(x==n-1){pass=true;break;}}if(!pass)return false;}return true;}
int main(int argc,char**argv){assert(argc==4);const U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),hi=lo+N-1;assert(N&&N%128==0&&lo>H+3&&hi<341550071728321ULL);
 std::vector<U> f{0,1},c;while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);for(U t=1;;++t){W z=1;for(U j=1;j<=t;++j)z=z*(t+j)/j;c.push_back(z/(t+1));if(c.back()>hi)break;}
 std::map<U,unsigned> shifts;for(unsigned t=1;t<=c.size();++t)for(unsigned s=2;s<f.size();++s)if(f[s]+c[t-1]+3<=hi)++shifts[f[s]+c[t-1]];
 U R=0;while((R+1)*(R+1)<=hi)++R;std::vector<unsigned> lp(R+1),ps;for(unsigned i=2;i<=R;++i){if(!lp[i]){lp[i]=i;ps.push_back(i);}for(U p:ps){if(p>lp[i]||p*i>R)break;lp[p*i]=p;}}
 const U left=(lo-H)|1,M=(hi-left)/2+1;std::vector<U> bits((M+63)/64+2,~0ULL);
 for(U p:ps){if(p==2)continue;U v=left+(p-left%p)%p;if(!(v&1))v+=p;v=std::max(v,p*p);for(U j=(v-left)/2;j<M;j+=p)bits[j/64]&=~(1ULL<<(j%64));}
 std::vector<U> candidates;U prefix=0;for(U parity=0;parity<2;++parity){const U start=lo+parity,L=N/2/64;std::vector<U> uncovered(L,~0ULL);std::vector<uint32_t> active(L);for(U j=0;j<L;++j)active[j]=j;
 for(auto [h,m]:shifts){if(h>H)break;if(!((start-h)&1))continue;++prefix;U off=(start-h-left)/2,q=off/64,r=off%64;size_t k=0;for(U j:active){U x=bits[q+j]>>r;if(r)x|=bits[q+j+1]<<(64-r);uncovered[j]&=~x;if(uncovered[j])active[k++]=j;}active.resize(k);}
 for(U j:active){U x=uncovered[j];while(x){unsigned k=__builtin_ctzll(x);candidates.push_back(start+2*(64*j+k));x&=x-1;}}}
 std::sort(candidates.begin(),candidates.end());U tests=0,zero=0,minimum=~0ULL,occ=0,indexed=0;for(U n:candidates){U count=0,ix=0;std::vector<U> primes;for(auto [h,m]:shifts){if(h+3>n)break;U p=n-h;if(!(p&1))continue;++tests;if(prime(p)){assert(h>H);++count;ix+=m;primes.push_back(p);}}std::cout<<"candidate "<<n<<" "<<count<<" "<<ix;for(U p:primes)std::cout<<" "<<p;std::cout<<"\n";minimum=std::min(minimum,count);zero+=!count;occ+=count;indexed+=ix;}
 std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<shifts.size()<<" "<<prefix<<" "<<ps.size()<<" "<<candidates.size()<<" "<<tests<<" "<<zero<<" "<<(candidates.empty()?0:minimum)<<" "<<occ<<" "<<indexed<<"\n";return zero?3:0;}
