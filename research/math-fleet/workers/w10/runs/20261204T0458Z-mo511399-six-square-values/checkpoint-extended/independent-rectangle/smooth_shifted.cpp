// Test every x with squarefree kernel(x+1) on the selected prime support. A pair
// b,c is exhaustive to X when b-1,c-1,c-b all have that same prime support.
#include <array>
#include <algorithm>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using W=uint64_t;using U=uint32_t;
constexpr std::array<U,6> primes{2,3,5,7,11,13};
static W root(W n){W x=std::sqrt((long double)n);while((__uint128_t)x*x>n)--x;while((__uint128_t)(x+1)*(x+1)<=n)++x;return x;}
template<U p> static void strip(W&n,U&mask,U bit){if constexpr(p==2){auto v=__builtin_ctzll(n);n>>=v;mask^=(v&1)*bit;}else while(n%p==0){n/=p;mask^=bit;}}
static bool kernel(W n,U count,U&mask){mask=0;strip<2>(n,mask,1);strip<3>(n,mask,2);strip<5>(n,mask,4);strip<7>(n,mask,8);if(count>=5)strip<11>(n,mask,16);if(count>=6)strip<13>(n,mask,32);if((n&7)!=1)return false;W r=root(n);return n==r*r;}
static bool sunit(W n,U count){for(U j=0;j<count;++j)while(n%primes[j]==0)n/=primes[j];return n==1;}
int main(int argc,char**argv){
 if(argc!=6)return 2;W A=std::stoull(argv[5]);W C=std::stoull(argv[1]),X=std::stoull(argv[2]);U m=std::stoul(argv[3]),threshold=std::stoul(argv[4]);if(m<4||m>6||C<3||X<1||(__uint128_t)C*X>UINT64_MAX-1 || A>=C || A==0)return 3;
 std::vector<W> bs{1};for(U j=0;j<m;j++){size_t size=bs.size();for(size_t i=0;i<size;i++)for(W z=bs[i];z<=(C-A)/primes[j];){z*=primes[j];bs.push_back(z);}}
 std::sort(bs.begin(),bs.end());for(W&b:bs)b+=A;
 std::map<std::pair<W,W>,std::vector<W>> hits;W inputs=0,checks=0,accepted_factors=0,inc=0,smooth_inc=0;auto t=std::chrono::steady_clock::now();
 for(U mask=0;mask<(1U<<m);mask++){
  W K=1;for(U j=0;j<m;j++)if(mask&(1U<<j))K*=primes[j];
  for(W y=1;y<=root((A*X+1)/K);y++){
   W n=K*y*y-1;if(!n || n%A)continue;W x=n/A;++inputs;std::array<std::vector<W>,64> parts;
   for(W b:bs){U k;++checks;if(!kernel(b*x+1,m,k))continue;++accepted_factors;
    for(W a:parts[k^mask]){hits[{a,b}].push_back(x);++inc;if(sunit(b-a,m))++smooth_inc;}parts[k].push_back(b);
   }
  }
 }
 U models=0,max_hits=0;for(auto&entry:hits){auto&xs=entry.second;if(xs.size()<threshold)continue;max_hits=std::max<U>(max_hits,xs.size());std::sort(xs.begin(),xs.end());std::cout<<A<<'\t'<<entry.first.first<<'\t'<<entry.first.second<<'\t'<<xs.size();for(W x:xs)std::cout<<'\t'<<x;std::cout<<'\n';++models;}
 std::cerr<<"coefficients="<<bs.size()<<" inputs="<<inputs<<" factor_checks="<<checks<<" accepted_factors="<<accepted_factors<<" verified_incidences="<<inc<<" smooth_difference_incidences="<<smooth_inc<<" unique_pairs="<<hits.size()<<" qualifying_models="<<models<<" best="<<max_hits<<" seconds="<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<'\n';
}
