#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>
using U=uint64_t;using W=__uint128_t;
// Independent byte sieve and shrinking target array. Catalans by central binomial.
U powmod(U a,U b,U m){U v=1;a%=m;while(b){if(b%2)v=W(v)*a%m;b/=2;a=W(a)*a%m;}return v;}
bool isprime(U n){if(n<2)return false;for(U p:{2,3,5,7,11,13,17,19,23,29,31,37}){if(n==p)return true;if(n%p==0)return false;}U d=n-1;int k=0;while(d%2==0){d/=2;++k;}for(U a:{2,325,9375,28178,450775,9780504,1795265022}){if(a%n==0)continue;U x=powmod(a,d,n);int j=0;if(x==1)continue;while(x!=n-1&&j<k-1){x=W(x)*x%n;++j;}if(x!=n-1)return false;}return true;}
int main(int argc,char**argv){assert(argc==4);const U lo=std::stoull(argv[1]),N=std::stoull(argv[2]),H=std::stoull(argv[3]),hi=lo+N-1;assert(lo>H+3&&hi<341550071728321ULL&&N<=UINT32_MAX);std::vector<U> f{1,2};while(f.back()<=hi)f.push_back(f[f.size()-1]+f[f.size()-2]);std::vector<U> c;for(U t=1;t<100;++t){W bin=1;for(U i=1;i<=t;++i)bin=bin*(t+i)/i;W a=bin/(t+1);if(a>hi)break;c.push_back(a);}std::vector<U> raw;for(U x:f)for(U y:c)if(x+y<=hi-3)raw.push_back(x+y);std::sort(raw.begin(),raw.end());std::vector<std::pair<U,U>> sh;for(U h:raw){if(sh.empty()||sh.back().first!=h)sh.push_back({h,1});else ++sh.back().second;}
U root=std::sqrt((long double)hi);while((root+1)*(root+1)<=hi)++root;while(root*root>hi)--root;std::vector<uint8_t> base(root+1,1);base[0]=base[1]=0;for(U p=2;p*p<=root;++p)if(base[p])for(U j=p*p;j<=root;j+=p)base[j]=0;std::vector<U> ps;for(U p=2;p<=root;++p)if(base[p])ps.push_back(p);
const U left=lo-H;std::vector<uint8_t> seg(N+H,1);for(U p:ps){U a=std::max(p*p,left+(p-left%p)%p);for(U j=a-left;j<N+H;j+=p)seg[j]=0;}
// Track counts only until two, removing targets as soon as a second distinct shift works.
std::vector<uint8_t> counts(N,0);std::vector<uint32_t> active(N);for(U i=0;i<N;++i)active[i]=i;U prefix=0;for(auto [h,m]:sh){if(h>H)break;++prefix;size_t k=0;for(uint32_t i:active){counts[i]+=seg[i+H-h];if(counts[i]<2)active[k++]=i;}active.resize(k);}
U tests=0,occ=0,ixocc=0,zero=0,one=0,prefix0=0,minall=std::numeric_limits<U>::max();for(U i:active){U n=lo+i,pre=counts[i],ix=0,actualpre=0;std::vector<U> pp;for(auto [h,m]:sh){if(h+3>n)break;U p=n-h;if(p%2==0)continue;++tests;if(isprime(p)){pp.push_back(p);ix+=m;actualpre+=h<=H;}}assert(actualpre==pre);U count=pp.size();std::cout<<"candidate "<<n<<" "<<pre<<" "<<count<<" "<<ix;for(U p:pp)std::cout<<" "<<p;std::cout<<"\n";prefix0+=!pre;zero+=!count;one+=count==1;occ+=count;ixocc+=ix;minall=std::min(minall,count);}
std::cout<<"summary "<<lo<<" "<<hi<<" "<<N<<" "<<H<<" "<<sh.size()<<" "<<prefix<<" "<<ps.size()<<" "<<active.size()<<" "<<prefix0<<" "<<tests<<" "<<zero<<" "<<one<<" "<<(active.empty()?0:minall)<<" "<<occ<<" "<<ixocc<<"\n";return zero?3:(one?4:0);}
