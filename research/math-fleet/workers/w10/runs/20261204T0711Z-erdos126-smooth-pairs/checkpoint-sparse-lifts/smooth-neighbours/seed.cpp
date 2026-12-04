#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using W=uint64_t;
const std::vector<W> primes={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
void generate(std::vector<W>&v,int j,int end,W cur,W high){
 if(j==end){v.push_back(cur);return;}
 for(;;){generate(v,j+1,end,cur,high);if(cur>high/primes[j])break;cur*=primes[j];}
}
int main(int argc,char**argv){
 if(argc!=4)return 2;W y=std::stoull(argv[1]),H=std::stoull(argv[2]),small=std::stoull(argv[3]);
 if(y>47||H>10000000000000ULL||small>64)return 3;
 int end=std::upper_bound(primes.begin(),primes.end(),y)-primes.begin();std::vector<W> a;generate(a,0,end,1,H);std::sort(a.begin(),a.end());
 std::vector<W> smallparts;for(auto u:a){if(u>small)break;smallparts.push_back(u);}
 size_t pairs=0;
 for(size_t i=0;i<a.size();i++){W A=a[i];if(A<=y*y*y)continue;
   for(W B:smallparts){if(B>=A||std::gcd(A,B)!=1)continue;if(std::binary_search(a.begin()+i+1,a.end(),A+B)){std::cout<<A<<' '<<B<<'\n';pairs++;}}
 }
 std::cerr<<"y="<<y<<" smooth_to_bound="<<a.size()<<" primitive_pairs="<<pairs<<'\n';
}
