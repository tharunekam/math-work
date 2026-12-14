#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <set>
#include <vector>
using U=uint64_t;using W=__uint128_t;
// Independent byte Eratosthenes + scatter actual prime locations into row masks; wider Catalan clusters.
U power(U a,U b,U m){U v=1;a%=m;while(b){if(b%2)v=W(v)*a%m;b/=2;a=W(a)*a%m;}return v;}
bool prime(U n){if(n<2)return false;for(U a:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n==a)return true;if(n%a==0)return false;}U d=n-1;int k=0;while(d%2==0){d/=2;++k;}for(U a:{2,3,5,7,11,13,17,19,23,29,31,37}){U x=power(a,d,n);if(x==1)continue;int j=0;while(x!=n-1&&j<k-1){x=W(x)*x%n;++j;}if(x!=n-1)return false;}return true;}
int main(int argc,char**argv){assert(argc==5);U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),K=std::stoull(argv[4]),hi=lo+N-1;assert(lo>H+3&&hi<341550071728321ULL&&N+H<UINT32_MAX&&K>=1&&K<=16);
std::vector<U> f{1,2},c;while(f.back()<=hi)f.push_back(f.back()+f[f.size()-2]);for(U t=1;t<100;++t){W bin=1;for(U i=1;i<=t;++i)bin=bin*(t+i)/i;W a=bin/(t+1);if(a>hi)break;c.push_back(a);}assert(c.size()<32);
U root=std::sqrt((long double)hi);while((root+1)*(root+1)<=hi)++root;while(root*root>hi)--root;std::vector<uint8_t> base(root+1,1);base[0]=base[1]=0;for(U p=2;p*p<=root;++p)if(base[p])for(U j=p*p;j<=root;j+=p)base[j]=0;std::vector<U> ps;for(U p=2;p<=root;++p)if(base[p])ps.push_back(p);
assert(lo>c.back()+H+3);std::vector<uint32_t> masks(N);U prefix=0,rows=0,pairs=0;for(U t=0;t<c.size();++t)for(U x:f)if(x+c[t]+3<=hi)++pairs;
for(U a=0;a<c.size();){U b=a;while(b+1<c.size()&&c[b+1]-c[a]<=2*H)++b;U left=lo-c[b]-H,M=hi-c[a]-left+1;assert(M<UINT32_MAX);std::vector<uint8_t> seg(M,1);for(U p:ps){U v=std::max(p*p,left+(p-left%p)%p);for(U j=v-left;j<M;j+=p)seg[j]=0;}std::vector<uint32_t> pp;for(U i=0;i<M;++i)if(seg[i])pp.push_back(i);
for(U t=a;t<=b;++t){bool row=false;for(U s=0;s<f.size();++s){U h=f[s]+c[t];if(f[s]>H)break;++prefix;row=true;U v=lo-h-left,w=v+N;auto it=std::lower_bound(pp.begin(),pp.end(),v),end=std::lower_bound(it,pp.end(),w);for(;it!=end;++it)masks[*it-v]|=uint32_t(1)<<(t+1);}rows+=row;}a=b+1;}
std::vector<U> hist(K+1);U tests=0,ixocc=0,diocc=0,rowocc=0,minrow=std::numeric_limits<U>::max(),minix=std::numeric_limits<U>::max(),low=0,zero=0,candidates=0;for(U i=0;i<N;++i){U pre=__builtin_popcount(masks[i]);++hist[std::min(K,pre)];if(pre>=K)continue;++candidates;U n=lo+i,full=0,actualpre=0,ix=0,mask=0;std::set<U> residuals;std::vector<std::pair<U,U>> witnesses;for(U t=0;t<c.size();++t){bool r=false,pr=false;for(U s=0;s<f.size();++s){U h=f[s]+c[t];if(h+3>n)break;U p=n-h;if(p%2==0)continue;++tests;if(prime(p)){r=true;pr|=f[s]<=H;++ix;residuals.insert(p);witnesses.push_back({t+1,s+2});}}if(r){++full;mask|=1ULL<<(t+1);}actualpre+=pr;}assert(actualpre==pre);std::cout<<"candidate "<<n<<" "<<pre<<" "<<full<<" "<<residuals.size()<<" "<<ix<<" "<<mask;for(auto [t,s]:witnesses)std::cout<<" "<<t<<":"<<s;std::cout<<"\n";rowocc+=full;diocc+=residuals.size();ixocc+=ix;minrow=std::min(minrow,full);minix=std::min(minix,ix);low+=full<K;zero+=!full;}
std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<K<<" "<<pairs<<" "<<prefix<<" "<<rows<<" "<<ps.size()<<" "<<candidates<<" "<<tests<<" "<<low<<" "<<zero<<" "<<(candidates?minrow:0)<<" "<<(candidates?minix:0)<<" "<<rowocc<<" "<<diocc<<" "<<ixocc;for(U z:hist)std::cout<<" "<<z;std::cout<<"\n";return zero?3:0;}
