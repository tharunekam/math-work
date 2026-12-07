// List every admissible terminal at positive odd r0 in the inclusive range.
#include <cassert>
#include <cmath>
#include <cstdlib>
#include <iostream>
using I=long long;
using J=__int128_t;
int main(int argc,char**argv){
 if(argc!=3)return 2;
 I lower=std::atoll(argv[1]),upper=std::atoll(argv[2]);
 if(lower<1 || upper>900000000 || lower>upper)return 2;
 for(I r=lower+(lower%2==0);r<=upper;r+=2){
  I g=(r*r-9)/8;
  int units=int((10-g%10)%10),digit=units;
  I n=g+units, B=0, scale=1;
  while(n){int next=int((digit-n%10+10)%10),delta=next-digit;
   B+=scale*std::abs(delta);n=(n+delta)/10;if(n)scale*=10;digit=next;}
  assert(B%10==0);
  I f=1+4*(B/5);
  int mod=f%64;
  if(mod!=1&&mod!=9&&mod!=17&&mod!=25&&mod!=33&&mod!=41&&mod!=49&&mod!=57)continue;
  I root=std::sqrt((long double)f);
  while((J)(root+1)*(root+1)<=f)++root;
  while((J)root*root>f)--root;
  if(root*root==f)std::cout<<(root-1)/2<<' '<<r<<' '<<digit<<' '<<units<<'\n';
 }
}
