#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using U=uint64_t;using W=__uint128_t;
U power(U a,U e,U n){U x=1;for(;e;e>>=1,a=W(a)*a%n)if(e&1)x=W(x)*a%n;return x;}
bool prime(U n){assert(n<341550071728321ULL);if(n<2)return false;for(U a:{2,3,5,7,11,13,17}){if(n==a)return true;if(n%a==0)return false;}U d=n-1;unsigned s=0;while(!(d&1)){d>>=1;++s;}for(U a:{2,3,5,7,11,13,17}){U x=power(a,d,n);if(x==1||x==n-1)continue;bool ok=false;for(unsigned i=1;i<s;++i){x=W(x)*x%n;if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
int main(int ac,char**av){assert(ac==4);U lo=std::stoull(av[1]),N=std::stoull(av[2]),H=std::stoull(av[3]),hi=lo+N-1;assert(N%128==0&&lo>H+3&&hi<341550071728321ULL);std::vector<U> f{0,1},c{1};while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);for(U t=0;c.back()<=hi;++t)c.push_back(W(c.back())*(4*t+2)/(t+2));std::map<U,U> sh;for(U s=2;s<f.size();++s)for(U t=1;t<c.size();++t)if(f[s]+c[t]+3<=hi)++sh[f[s]+c[t]];
U R=0;while((R+1)*(R+1)<=hi)++R;std::vector<unsigned> lp(R+1),ps;for(unsigned i=2;i<=R;++i){if(!lp[i]){lp[i]=i;ps.push_back(i);}for(U p:ps){if(p>lp[i]||p*i>R)break;lp[p*i]=p;}}
U left=(lo-H)|1,M=(hi-left)/2+1;std::vector<U> bits((M+63)/64+2,~0ULL);for(U p:ps){if(p==2)continue;U v=left+(p-left%p)%p;if(!(v&1))v+=p;v=std::max(v,p*p);for(U j=(v-left)/2;j<M;j+=p)bits[j/64]&=~(1ULL<<(j%64));}
std::vector<U> cand;U prefix=0;for(U parity=0;parity<2;++parity){U start=lo+parity,L=N/128;std::vector<U> un(L,~0ULL);std::vector<uint32_t> active(L);for(U j=0;j<L;++j)active[j]=j;for(auto [h,m]:sh){if(h>H)break;if(!((start-h)&1))continue;++prefix;U off=(start-h-left)/2,q=off/64,r=off%64;size_t k=0;for(U j:active){U x=bits[q+j]>>r;if(r)x|=bits[q+j+1]<<(64-r);un[j]&=~x;if(un[j])active[k++]=j;}active.resize(k);}for(U j:active){U x=un[j];while(x){unsigned k=__builtin_ctzll(x);cand.push_back(start+2*(64*j+k));x&=x-1;}}}
std::sort(cand.begin(),cand.end());U tests=0,occ=0,ixocc=0,zero=0,minimum=~0ULL;for(U n:cand){std::vector<U> pp;U ix=0;for(auto [h,m]:sh){if(h+3>n)break;U p=n-h;if(!(p&1))continue;++tests;if(prime(p)){assert(h>H);pp.push_back(p);ix+=m;}}U count=pp.size();std::cout<<"candidate "<<n<<" "<<count<<" "<<ix;for(U p:pp)std::cout<<" "<<p;std::cout<<"\n";zero+=!count;occ+=count;ixocc+=ix;minimum=std::min(minimum,count);}std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<sh.size()<<" "<<prefix<<" "<<ps.size()<<" "<<cand.size()<<" "<<tests<<" "<<zero<<" "<<(cand.empty()?0:minimum)<<" "<<occ<<" "<<ixocc<<"\n";return zero?3:0;}
