// Exhaustive one-anchor square-class triples, with exact verification after a cheap parity filter.
#include <algorithm>
#include <array>
#include <cmath>
#include <bit>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <tuple>
#include <vector>
using U=uint32_t;using W=uint64_t;
U mix(U p){W x=p+0x9e3779b97f4a7c15ULL;x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;x=(x^(x>>27))*0x94d049bb133111ebULL;return (U)(x^(x>>31));}
using I=int64_t;using U128=__uint128_t;
static I inverse(I a,I p){I b=p,v=1,w=0;while(b){I q=a/b,r=a%b,t=v-q*w;a=b;b=r;v=w;w=t;}return(v%p+p)%p;}
static bool square(U128 n){W z=std::sqrt((long double)n);while((U128)z*z>n)--z;while((U128)(z+1)*(z+1)<=n)++z;return (U128)z*z==n;}
static std::vector<U> signatures_segmented(U N,U M){
 std::vector<U> sig((size_t)(N+1)*M),rem(N+1),code(N+1),primes;
 U lim=std::sqrt((double)N*M+1)+1;
 std::vector<bool> sieve(lim+1,true);for(U p=2;p<=lim;p++)if(sieve[p]){primes.push_back(p);for(U i=p*p;i<=lim;i+=p)sieve[i]=false;}
 for(U x=1;x<=M;x++){
  std::fill(code.begin(),code.end(),0);for(U a=1;a<=N;a++)rem[a]=a*x+1;
  for(U p:primes){if((W)p*p>(W)N*x+1)break;if(x%p==0)continue;U first=p-inverse(x%p,p);U key=mix(p);
   for(U a=first;a<=N;a+=p){while(rem[a]%p==0){rem[a]/=p;code[a]^=key;}}
  }
  for(U a=1;a<=N;a++)sig[(size_t)a*M+x-1]=code[a]^(rem[a]>1?mix(rem[a]):0);
 }
 return sig;
}
int main(int argc,char**argv){
 if(argc!=5)return 2;U N=std::stoul(argv[1]),H=std::stoul(argv[2]),M=std::stoul(argv[3]),threshold=std::stoul(argv[4]);if(M>8192 || H>M || !threshold || threshold>M || (W)N*M>85000000 || (W)N*H>2000000)return 3;
 U top=N*H+1;std::vector<U> spf(top+1),ker(top+1),bits(top+1);ker[1]=1;
 for(U p=2;p<=top;p++)if(!spf[p])for(U j=p;j<=top;j+=p)if(!spf[j])spf[j]=p;
 for(U n=2;n<=top;n++){U p=spf[n],j=n/p;if(j%p==0){ker[n]=ker[j/p];bits[n]=bits[j/p];}else{ker[n]=ker[j]*p;bits[n]=bits[j]^mix(p);}}
 auto signature=signatures_segmented(N,M);
 W all=0,bins=0,filtered=0,rows=0;std::set<std::array<U,3>> emitted;auto clk=std::chrono::steady_clock::now();
 for(U t=1;t<=H;t++){
  std::vector<std::vector<U>> coeff(t*N+2),multiples(t*N+2);std::vector<U> occupied;
  for(U a=1;a<=N;a++){U k=ker[t*a+1];if(coeff[k].empty())occupied.push_back(k);coeff[k].push_back(a);}
  for(U k:occupied){std::vector<U> divisors{1};for(U n=k;n>1;){U p=spf[n];n/=p;auto count=divisors.size();for(size_t i=0;i<count;i++)divisors.push_back(divisors[i]*p);}for(U d:divisors)multiples[d].push_back(k/d);}
  for(U g=1;g*g<=t*N+1;g++)for(U d:multiples[g]){
   if(d<g)continue;U gd=g*d;
   for(U e:multiples[d]){
    if(e<d || std::gcd(g,e)!=1)continue;U ge=g*e,de=d*e;if(coeff[ge].empty())continue;bins++;
    for(U a:coeff[gd])for(U b:coeff[ge]){
     if(gd==ge && a>=b)continue;const U *aa=signature.data()+(size_t)a*M,*bb=signature.data()+(size_t)b*M;
     for(U c:coeff[de]){
      if(ge==de && b>=c)continue;all++;
      const U *cc=signature.data()+(size_t)c*M;U count=0;for(U i=0;i<M;i++)count+=((aa[i]^bb[i])==cc[i]);if(count<threshold)continue;filtered++;
      std::vector<U> xs;for(U i=0;i<M;i++)if((aa[i]^bb[i])==cc[i]){U x=i+1;if(square((U128)(a*x+1)*(b*x+1)*(c*x+1)))xs.push_back(x);}
      if(xs.size()<threshold || xs.front()!=t)continue;
      U scale=std::gcd(std::gcd(a,b),c);std::array<U,3> abc{a/scale,b/scale,c/scale};std::sort(abc.begin(),abc.end());
      // Keep each positive input after scaling. A normalized model can have distinct rows from several scales.
      emitted.insert(abc);rows++;std::cout<<abc[0]<<'\t'<<abc[1]<<'\t'<<abc[2]<<'\t'<<xs.size();for(U x:xs)std::cout<<'\t'<<x*scale;std::cout<<'\n';
     }
    }
   }
  }
  std::cerr<<"anchor="<<t<<" cumulative_square_incidence="<<all<<" primitive_models="<<emitted.size()<<" rows="<<rows<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-clk).count()<<'\n';
 }
 std::cerr<<"total kernel_triples="<<bins<<" incidence="<<all<<" parity_survivors="<<filtered<<" rows="<<rows<<" distinct="<<emitted.size()<<'\n';
}
