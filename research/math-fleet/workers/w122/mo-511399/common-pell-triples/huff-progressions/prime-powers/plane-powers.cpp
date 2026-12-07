#include <algorithm>
#include <cassert>
#include <gmpxx.h>
#include <iostream>
#include <vector>
using Z=mpz_class;
struct Choice {Z x; unsigned p,e;};
Z root(const Z& v){Z r;mpz_sqrt(r.get_mpz_t(),v.get_mpz_t());return r;}
int main(int argc,char** argv){
  unsigned primeCap=argc>1?std::stoul(argv[1]):97;
  const Z cap=[](){Z z;mpz_ui_pow_ui(z.get_mpz_t(),10,103);return z;}();
  std::vector<Choice> powers;
  for(unsigned p=2;p<=primeCap;p++){
    bool prime=true;for(unsigned t=2;t*t<=p;t++)if(p%t==0){prime=false;break;}
    if(!prime)continue;
    Z x=1;for(unsigned e=1;(x*=p)<=cap;e++)if(x>65536)powers.push_back({x,p,e});
  }
  std::sort(powers.begin(),powers.end(),[](const Choice& a,const Choice& b){return a.x<b.x;});
  unsigned long long models=0,allOdd=0,allPrimePower=0,checks=0,hits=0;
  Z a,b;
  while(std::cin>>a>>b){
    const Z c=a+b,pair=a*b;assert(a>0&&a<b&&c<cap);
    const Z odd=root(pair+2*c-1),even=(mpz_even_p(pair.get_mpz_t())?odd:root(4*pair+4*c-1)),cmax=c-1;
    Z uOdd=std::min(odd,cmax),uEven=std::min(even,cmax);
    bool occ=uOdd<65537, ev=uEven<131072;
    allOdd+=occ;allPrimePower+=occ&&ev;models++;
    for(auto& pp:powers){
      if(pp.x>uEven)break;
      if(pp.p!=2&&pp.x>uOdd)continue;
      Z prod=(1+a*pp.x)*(1+b*pp.x)*(1+c*pp.x);checks++;
      if(!mpz_perfect_square_p(prod.get_mpz_t()))continue;
      hits++;std::cout<<a<<" "<<b<<" "<<pp.x<<" "<<pp.p<<" "<<pp.e<<" "<<root(prod)<<"\n";
    }
  }
  std::cerr<<"models "<<models<<" allOdd "<<allOdd<<" allPrimePowers "<<allPrimePower<<" basePrimeMax "<<primeCap<<" beyond65536 "<<checks<<" squares "<<hits<<"\n";
}
