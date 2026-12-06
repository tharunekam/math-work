#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using std::uint64_t;
int main(int argc,char**argv){
 if(argc!=2) return 2;
 const uint64_t limit=std::stoull(argv[1]);int d;mpz_class R;
 while(std::cin>>d>>R){
  const uint64_t step=d/std::gcd(d,2);
  uint64_t tests=0;std::vector<uint64_t> factors;
  for(uint64_t residue:std::vector<uint64_t>{1,step-1}){
   uint64_t first=residue;if(first<3)first+=step;
   for(uint64_t p=first;p<=limit;p+=step){
    if(!(p&1)||p%3==0||p%5==0||p%7==0||p%11==0||p%13==0)continue;
    ++tests;if(mpz_divisible_ui_p(R.get_mpz_t(),p))factors.push_back(p);
   }
  }
  for(uint64_t p:{3,5,7,11,13})if(mpz_divisible_ui_p(R.get_mpz_t(),p))factors.push_back(p);
  std::sort(factors.begin(),factors.end());factors.erase(std::unique(factors.begin(),factors.end()),factors.end());
  std::cout<<d<<" "<<limit<<" "<<tests<<" "<<factors.size();for(uint64_t p:factors)std::cout<<" "<<p;std::cout<<std::endl;
 }
}