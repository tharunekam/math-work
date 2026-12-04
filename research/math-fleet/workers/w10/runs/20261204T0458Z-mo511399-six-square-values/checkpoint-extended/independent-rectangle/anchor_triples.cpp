// Exhaustive one-anchor square-class triples, with exact verification after a cheap parity filter.
#include <algorithm>
#include <array>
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
int main(int argc,char**argv){
 if(argc!=5)return 2;U N=std::stoul(argv[1]),H=std::stoul(argv[2]),M=std::stoul(argv[3]),threshold=std::stoul(argv[4]);if(M>256 || H>M || !threshold || threshold>M || (W)N*M>60000000)return 3;
 U top=N*M+1;std::vector<U> spf(top+1),ker(top+1),bits(top+1);ker[1]=1;
 for(U p=2;p<=top;p++)if(!spf[p])for(U j=p;j<=top;j+=p)if(!spf[j])spf[j]=p;
 for(U n=2;n<=top;n++){U p=spf[n],j=n/p;if(j%p==0){ker[n]=ker[j/p];bits[n]=bits[j/p];}else{ker[n]=ker[j]*p;bits[n]=bits[j]^mix(p);}}
 std::vector<std::array<U,256>> signatures(N+1);for(U a=1;a<=N;a++)for(U x=1;x<=M;x++)signatures[a][x-1]=bits[a*x+1];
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
     if(gd==ge && a>=b)continue;std::array<U,256> pair_bits;for(U i=0;i<M;i++)pair_bits[i]=signatures[a][i]^signatures[b][i];
     for(U c:coeff[de]){
      if(ge==de && b>=c)continue;all++;
      U count=0;for(U i=0;i<M;i++)count+=(pair_bits[i]==signatures[c][i]);if(count<threshold)continue;filtered++;
      std::vector<U> xs;for(U i=0;i<M;i++)if(pair_bits[i]==signatures[c][i]){U x=i+1,A=ker[a*x+1],B=ker[b*x+1],G=std::gcd(A,B);if((W)(A/G)*(B/G)==ker[c*x+1])xs.push_back(x);}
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
