#include <algorithm>
#include <array>
#include <atomic>
#include <cassert>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <mutex>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
#include <omp.h>
using u64=uint64_t;
using u32=uint32_t;
using u128=__uint128_t;
u64 isqrt(u64 n){u64 r=(u64)std::sqrt((long double)n);while((u128)(r+1)*(r+1)<=n)++r;while((u128)r*r>n)--r;return r;}
bool square128(u128 n){u64 r=(u64)std::sqrt((long double)n);while((u128)(r+1)*(r+1)<=n)++r;while((u128)r*r>n)--r;return (u128)r*r==n;}
u64 inverse(u64 a,u64 m){int64_t t=0,nt=1,r=m,nr=a%m;while(nr){int64_t q=r/nr;auto z=t-q*nt;t=nt;nt=z;z=r-q*nr;r=nr;nr=z;}if(r!=1)throw std::runtime_error("no inverse");t%=int64_t(m);if(t<0)t+=m;return t;}
struct Shared{
 int X, Bmax;
 std::vector<u32> primes,sp,rootStart,rootValues,sfU,sqU;
 Shared(int x,int bm):X(x),Bmax(bm),sp(std::max(x+2,(int)isqrt((u64)bm*x+1)+2)),rootStart(x+2),sfU(x+1),sqU(x+1){
  for(u32 i=2;i<sp.size();++i){if(!sp[i]){sp[i]=i;primes.push_back(i);}for(u32 p:primes){if(p>sp[i]||(u64)i*p>=sp.size())break;sp[i*p]=p;}}
  rootValues.push_back(0); rootStart[1]=0;
  for(int n=1;n<=X;++n){
   u32 q=n+1, sf=1,sq=1;
   while(q>1){u32 p=sp[q],e=0;do{q/=p;++e;}while(q%p==0);for(u32 j=0;j<e/2;++j)sq*=p;if(e&1)sf*=p;}
   sfU[n]=sf;sqU[n]=sq;
   if(n==1){rootStart[2]=rootValues.size();continue;}
   std::vector<u64> rr{0};u64 mod=1; q=n;
   while(q>1){u32 p=sp[q];u64 pp=1;do{q/=p;pp*=p;}while(q%p==0);
    std::vector<u64> rp;
    if(p!=2)rp={1,pp-1};else if(pp==2)rp={1};else if(pp==4)rp={1,3};else rp={1,pp-1,1+pp/2,pp/2-1};
    u64 inv=inverse(mod%pp,pp);std::vector<u64> next;
    for(u64 a:rr)for(u64 b:rp)next.push_back(a+mod*(((b+pp-a%pp)%pp*inv)%pp));
    rr.swap(next);mod*=pp;
   }
   std::sort(rr.begin(),rr.end());
   if(std::adjacent_find(rr.begin(),rr.end())!=rr.end())throw std::runtime_error("duplicate CRT root");
   for(u64 r:rr){if(r*r%n!=1)throw std::runtime_error("bad CRT root");rootValues.push_back(r);}
   rootStart[n+1]=rootValues.size();
  }
 }
};
struct Hit{u64 c; std::vector<u32> xs;};
struct Result{u32 b;u64 generated=0,anchor_matches=0,anchor_models=0;unsigned best=0;std::vector<Hit> rich;std::vector<unsigned char> counts;std::vector<std::array<u32,6>> marks;u64 d0=0,s0=0;};
Result search(const Shared&S,u32 b,u64 cap,unsigned keep=4,bool retain=false){
 Result out;out.b=b;u64 v0=2*(b+1),s0=1;
 for(u64 p:S.primes){if(p*p>v0)break;while(v0%(p*p)==0){v0/=p*p;s0*=p;}}
 out.d0=v0;out.s0=s0;
 u64 ak=isqrt((cap+1)/v0);
 std::vector<unsigned char> counts(ak+1,0);std::vector<std::array<u32,6>>marks(ak+1);
 for(u64 k=1;k<=ak;++k){u64 c=v0*k*k-1;if(c>b){counts[k]=1;marks[k][0]=1;++out.anchor_models;}}
 std::vector<u64>sf(S.X+1);std::vector<u32>sq(S.X+1,1);
 for(int x=1;x<=S.X;++x)sf[x]=(u64)b*x+1;
 for(u64 p:S.primes){u64 pp=p*p;if(pp>(u64)b*S.X+1)break;if(b%p==0)continue;
  u64 first=pp-inverse(b,pp);
  for(u64 x=first;x<=(u64)S.X;x+=pp){while(sf[x]%pp==0){sf[x]/=pp;sq[x]*=p;}}
 }
 for(u64 x=2;x<=(u64)S.X;++x){
  u64 g=std::gcd<u64>(std::gcd<u64>(S.sfU[x],b-1),sf[x]);
  u64 d=(S.sfU[x]/g)*(sf[x]/g), s=(u64)S.sqU[x]*sq[x]*g;
  if((u128)s*s*d!=(u128)(x+1)*(b*x+1))throw std::runtime_error("squareclass identity");
  u64 km=isqrt((cap*x+1)/d), low=isqrt(((u64)b*x+1)/d)+1;
  if(km<low)continue;
  u64 sr=s%x;
  for(u32 j=S.rootStart[x];j<S.rootStart[x+1];++j){
   u64 k=sr*S.rootValues[j]%x;
   if(k<low)k+=((low-k+x-1)/x)*x;
   for(;k<=km;k+=x){
    ++out.generated;u64 prod=d*k*k;
    if(prod%x!=1)throw std::runtime_error("root arithmetic");
    u64 c=(prod-1)/x;if(c<=b||c>cap)throw std::runtime_error("coefficient bound");
    if((c+1)%v0)continue;u64 z=(c+1)/v0,ka=isqrt(z);if(ka*ka!=z)continue;
    if(ka>ak||!counts[ka])throw std::runtime_error("anchor index");
    ++out.anchor_matches;
    if(counts[ka]<6){marks[ka][counts[ka]]=x;++counts[ka];}
    if(counts[ka]==6){
     for(auto m:marks[ka]){u128 f=(u128)(m+1)*((u64)b*m+1)*(c*m+1);if(!square128(f))throw std::runtime_error("candidate arithmetic");}
    }
   }
  }
 }
 for(u64 k=1;k<=ak;++k){out.best=std::max<unsigned>(out.best,counts[k]);if(counts[k]>=keep){Hit h;h.c=v0*k*k-1;for(unsigned j=0;j<counts[k];++j)h.xs.push_back(marks[k][j]);out.rich.push_back(h);}}
 if(retain){out.counts=std::move(counts);out.marks=std::move(marks);}
 return out;
}
void print(const Result&r){
 std::cout<<"{\"b\":"<<r.b<<",\"anchor_models\":"<<r.anchor_models<<",\"generated\":"<<r.generated<<",\"anchor_matches\":"<<r.anchor_matches<<",\"best\":"<<r.best<<",\"rich\":[";
 for(size_t i=0;i<r.rich.size();++i){if(i)std::cout<<",";std::cout<<"{\"a\":1,\"b\":"<<r.b<<",\"c\":"<<r.rich[i].c<<",\"x\":[";for(size_t j=0;j<r.rich[i].xs.size();++j){if(j)std::cout<<",";std::cout<<r.rich[i].xs[j];}std::cout<<"]}";}
 std::cout<<"]}\n"<<std::flush;
}
void selftest(){
 Shared s(300,16);u64 checked=0;
 for(u32 b=2;b<=16;++b){auto r=search(s,b,2000,1,true);
  for(u64 k=1;k<r.counts.size();++k){u64 c=r.d0*k*k-1;if(c<=b)continue;std::vector<u32>br;
   for(u32 x=1;x<=300;++x)if(square128((u128)(x+1)*((u64)b*x+1)*(c*x+1)))br.push_back(x);
   if(r.counts[k]!=std::min<size_t>(br.size(),6))throw std::runtime_error("brute count mismatch");
   for(size_t j=0;j<r.counts[k];++j)if(r.marks[k][j]!=br[j])throw std::runtime_error("brute mark mismatch");++checked;
  }
 }
 Shared known(1000,2);auto r=search(known,2,100,1,true);bool found=false;for(auto h:r.rich)if(h.c==53){found=h.xs==std::vector<u32>{1,8,12,25,840};}
 if(!found)throw std::runtime_error("known five failed");
 std::cerr<<"selftest_models="<<checked<<" known_five=true\n";
}
int main(int argc,char**argv){
 try{
 selftest();if(argc==2&&std::string(argv[1])=="--selftest")return 0;
 if(argc!=6){std::cerr<<"usage: inverse_anchor X b_min b_max c_max threads\n";return 2;}
 int X=std::stoi(argv[1]),lo=std::stoi(argv[2]),hi=std::stoi(argv[3]),threads=std::stoi(argv[5]);u64 cap=std::stoull(argv[4]);
 if(X<2||X>10000000||lo<2||hi<lo||hi>10000||(u128)X*cap>UINT64_MAX/2)throw std::runtime_error("parameter bound");
 auto start=std::chrono::steady_clock::now();Shared s(X,hi);std::mutex mu;
 std::cerr<<"CRT_roots="<<s.rootValues.size()<<" X="<<X<<" b="<<lo<<".."<<hi<<" c_max="<<cap<<" threads="<<threads<<"\n";
 omp_set_num_threads(threads);
 #pragma omp parallel for schedule(dynamic,1)
 for(int b=lo;b<=hi;++b){auto r=search(s,b,cap);std::lock_guard<std::mutex>l(mu);print(r);}
 std::cerr<<"seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<"\n";
 }catch(const std::exception&e){std::cerr<<"ERROR "<<e.what()<<"\n";return 1;}return 0;
}
