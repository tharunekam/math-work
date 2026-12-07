#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
using U=std::uint64_t;
using V=__uint128_t;
std::pair<U,U> fib(U n,U m){
 U a=0,b=1;
 for(int j=63-__builtin_clzll(n);j>=0;--j){
  U c=V(a)*(2*b+m-a)%m;
  U f=(V(a)*a+V(b)*b)%m;
  if((n>>j)&1){a=f;b=c+f;if(b>=m)b-=m;}else{a=c;b=f;}
 }
 return {a,b};
}
int main(int argc,char** argv){
 if(argc!=2)return 2;
 const U T=std::strtoull(argv[1],nullptr,10);
 if(T!=25920&&T!=34560&&T!=43200)return 3;
 const U lo=U(1)<<32,hi=U(1)<<36;
 std::array<U,2> residues={1,T/2-1};
 std::array<unsigned,10> wheel={7,11,13,17,19,23,29,31,37,41};
 U candidates=0,tested=0,full=0,exact=0;
 for(auto residue:residues){
  U x=(lo/T)*T+residue;
  while(x<=lo)x+=T;
  for(;x<=hi;x+=T){
   ++candidates;
   bool divisible=false;
   for(auto q:wheel)if(x%q==0){divisible=true;break;}
   if(divisible)continue;
   ++tested;
   if(fib(T,x)!=std::make_pair(U(0),U(1)))continue;
   ++full;
   bool primitive=true;for(auto q:{2,3,5})if(fib(T/q,x)==std::make_pair(U(0),U(1))){primitive=false;break;}
   if(primitive){++exact;std::cout<<"possible_exact "<<x<<"\n";}
  }
 }
 std::cout<<"period "<<T<<" normalized "<<T/6<<" lower_exclusive "<<lo<<" upper_inclusive "<<hi<<" candidates "<<candidates<<" tested "<<tested<<" full "<<full<<" possible_exact "<<exact<<"\n";
}
