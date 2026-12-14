#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <vector>
using U=uint64_t; using W=__uint128_t;
// Generation 86: a two-witness prefix screen; all targets failing it get a full census.
U mpow(U a,U e,U n){U r=1; for(;e;e>>=1,a=W(a)*a%n) if(e&1)r=W(r)*a%n;return r;}
bool prime(U n){assert(n<341550071728321ULL); if(n<2)return false;for(U a:{2,3,5,7,11,13,17}){if(n==a)return true;if(n%a==0)return false;}U d=n-1,k=0;while(!(d&1)){d>>=1;++k;}for(U a:{2,3,5,7,11,13,17}){U x=mpow(a,d,n);if(x==1||x==n-1)continue;bool ok=false;for(U j=1;j<k;++j){x=W(x)*x%n;if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
int main(int argc,char**argv){assert(argc==4); U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),hi=lo+N-1;assert(N%128==0&&lo>H+3&&hi<341550071728321ULL);std::vector<U> f{0,1},c{1};while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);for(U t=0;c.back()<=hi;++t)c.push_back(W(c.back())*(4*t+2)/(t+2));std::map<U,U> shifts;for(U s=2;s<f.size();++s)for(U t=1;t<c.size();++t)if(f[s]+c[t]+3<=hi)++shifts[f[s]+c[t]];
U root=std::sqrt((long double)hi);while((root+1)*(root+1)<=hi)++root;while(root*root>hi)--root;std::vector<unsigned> lp(root+1),ps;for(unsigned i=2;i<=root;++i){if(!lp[i]){lp[i]=i;ps.push_back(i);}for(U p:ps){if(p>lp[i]||p*i>root)break;lp[p*i]=p;}}
U left=(lo-H)|1,M=(hi-left)/2+1;std::vector<U> bits((M+63)/64+2,~0ULL);for(U p:ps){if(p==2)continue;U v=left+(p-left%p)%p;if(!(v&1))v+=p;v=std::max(v,p*p);for(U j=(v-left)/2;j<M;j+=p)bits[j/64]&=~(1ULL<<(j%64));}
std::map<U,unsigned> candidates;U prefix=0;for(U parity=0;parity<2;++parity){U start=lo+parity,L=N/128;std::vector<U> once(L),twice(L);std::vector<uint32_t> active(L);for(U j=0;j<L;++j)active[j]=j;for(auto [h,m]:shifts){if(h>H)break;if(!((start-h)&1))continue;++prefix;U off=(start-h-left)/2,q=off/64,r=off%64;size_t k=0;for(U j:active){U x=bits[q+j]>>r;if(r)x|=bits[q+j+1]<<(64-r);twice[j]|=once[j]&x;once[j]|=x;if(twice[j]!=~0ULL)active[k++]=j;}active.resize(k);}for(U j:active){U x=~twice[j];while(x){unsigned k=__builtin_ctzll(x);candidates.emplace(start+2*(64*j+k),(once[j]>>k)&1);x&=x-1;}}}
U tests=0,occ=0,ixocc=0,zero=0,one=0,minall=std::numeric_limits<U>::max(),prefix0=0;for(auto [n,pre]:candidates){std::vector<U> pp;U ix=0,actualpre=0;for(auto [h,m]:shifts){if(h+3>n)break;U p=n-h;if(!(p&1))continue;++tests;if(prime(p)){pp.push_back(p);ix+=m;actualpre+=h<=H;}}assert(actualpre==pre);U count=pp.size();std::cout<<"candidate "<<n<<" "<<pre<<" "<<count<<" "<<ix;for(U p:pp)std::cout<<" "<<p;std::cout<<"\n";prefix0+=!pre;zero+=!count;one+=count==1;occ+=count;ixocc+=ix;minall=std::min(minall,count);}
std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<shifts.size()<<" "<<prefix<<" "<<ps.size()<<" "<<candidates.size()<<" "<<prefix0<<" "<<tests<<" "<<zero<<" "<<one<<" "<<(candidates.empty()?0:minall)<<" "<<occ<<" "<<ixocc<<"\n";return zero?3:(one?4:0);}
