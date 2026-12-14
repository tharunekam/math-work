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
// G87: all Catalan rows, short Fibonacci prefix in clustered translated prime intervals. Based on G86 bitmap sieve.
U power(U a,U e,U n){U r=1;for(;e;e>>=1,a=W(a)*a%n)if(e&1)r=W(r)*a%n;return r;}
bool prime(U n){assert(n<341550071728321ULL);if(n<2)return false;for(U a:{2,3,5,7,11,13,17}){if(n==a)return true;if(n%a==0)return false;}U d=n-1,k=0;while(!(d&1)){d>>=1;++k;}for(U a:{2,3,5,7,11,13,17}){U x=power(a,d,n);if(x==1||x==n-1)continue;bool ok=false;for(U j=1;j<k;++j){x=W(x)*x%n;if(x==n-1){ok=true;break;}}if(!ok)return false;}return true;}
int main(int argc,char**argv){assert(argc==5);U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),K=std::stoull(argv[4]),hi=lo+N-1;assert(N%128==0&&lo>H+3&&hi<341550071728321ULL&&K>=1&&K<=16);
std::vector<U> f{0,1},c{1};while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);for(U t=0;c.back()<=hi;++t)c.push_back(W(c.back())*(4*t+2)/(t+2));U root=std::sqrt((long double)hi);while((root+1)*(root+1)<=hi)++root;while(root*root>hi)--root;std::vector<unsigned> lp(root+1),ps;for(unsigned i=2;i<=root;++i){if(!lp[i]){lp[i]=i;ps.push_back(i);}for(U p:ps){if(p>lp[i]||p*i>root)break;lp[p*i]=p;}}
struct Block{U first,last,left;std::vector<U> bits;};std::vector<Block> blocks;U last=c.size()-2;assert(lo>c[last]+H+3);for(U a=1;a<=last;){U b=a;while(b<last&&c[b+1]-c[a]<=H)++b;U left=(lo-c[b]-H)|1,M=(hi-c[a]-left)/2+1;std::vector<U> bits((M+63)/64+2,~0ULL);for(U p:ps){if(p==2)continue;U v=left+(p-left%p)%p;if(!(v&1))v+=p;v=std::max(v,p*p);for(U j=(v-left)/2;j<M;j+=p)bits[j/64]&=~(1ULL<<(j%64));}blocks.push_back({a,b,left,std::move(bits)});a=b+1;}
std::map<U,U> candidates;std::vector<U> hist(K+1);U prefix=0,rows=0,pairs=0;for(U t=1;t<c.size();++t){bool row=false;for(U s=2;s<f.size();++s){U h=f[s]+c[t];if(h+3<=hi)++pairs;if(f[s]<=H&&h+3<=hi){++prefix;row=true;}}rows+=row;}
for(U parity=0;parity<2;++parity){U start=lo+parity,L=N/128;std::vector<std::vector<U>> ge(K,std::vector<U>(L));std::vector<U> row(L);std::vector<uint32_t> active(L);for(U j=0;j<L;++j)active[j]=j;
for(const auto& block:blocks)for(U t=block.first;t<=block.last;++t){const auto& bits=block.bits;U left=block.left;for(U j:active)row[j]=0;for(U s=2;s<f.size();++s){U h=f[s]+c[t];if(f[s]>H)break;if(!((start-h)&1))continue;U off=(start-h-left)/2,q=off/64,r=off%64;for(U j:active){U x=bits[q+j]>>r;if(r)x|=bits[q+j+1]<<(64-r);row[j]|=x;}}
size_t k=0;for(U j:active){for(U z=K-1;z>0;--z)ge[z][j]|=ge[z-1][j]&row[j];ge[0][j]|=row[j];if(ge[K-1][j]!=~0ULL)active[k++]=j;}active.resize(k);}
for(U j=0;j<L;++j){hist[0]+=__builtin_popcountll(~ge[0][j]);for(U z=1;z<K;++z)hist[z]+=__builtin_popcountll(ge[z-1][j]&~ge[z][j]);hist[K]+=__builtin_popcountll(ge[K-1][j]);U x=~ge[K-1][j];while(x){unsigned k=__builtin_ctzll(x);U pre=0;for(U z=0;z<K;++z)pre+=(ge[z][j]>>k)&1;candidates.emplace(start+2*(64*j+k),pre);x&=x-1;}}}
U tests=0,ixocc=0,diocc=0,rowocc=0,minrow=std::numeric_limits<U>::max(),minix=std::numeric_limits<U>::max(),low=0,zero=0;for(auto [n,pre]:candidates){U full=0,actualpre=0,ix=0,mask=0;std::set<U> pp;std::vector<std::pair<U,U>> witnesses;for(U t=1;t<c.size();++t){bool r=false,pr=false;for(U s=2;s<f.size();++s){U h=f[s]+c[t];if(h+3>n)break;U p=n-h;if(!(p&1))continue;++tests;if(prime(p)){r=true;pr|=f[s]<=H;++ix;pp.insert(p);witnesses.push_back({t,s});}}if(r){++full;mask|=1ULL<<t;}actualpre+=pr;}assert(actualpre==pre);std::cout<<"candidate "<<n<<" "<<pre<<" "<<full<<" "<<pp.size()<<" "<<ix<<" "<<mask;for(auto [t,s]:witnesses)std::cout<<" "<<t<<":"<<s;std::cout<<"\n";rowocc+=full;diocc+=pp.size();ixocc+=ix;minrow=std::min(minrow,full);minix=std::min(minix,ix);low+=full<K;zero+=!full;}
std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<K<<" "<<pairs<<" "<<prefix<<" "<<rows<<" "<<ps.size()<<" "<<candidates.size()<<" "<<tests<<" "<<low<<" "<<zero<<" "<<(candidates.empty()?0:minrow)<<" "<<(candidates.empty()?0:minix)<<" "<<rowocc<<" "<<diocc<<" "<<ixocc;for(U z:hist)std::cout<<" "<<z;std::cout<<"\n";return zero?3:0;}
