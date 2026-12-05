#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>

using Z = mpz_class;
using U = std::uint64_t;
const std::vector<int> primes = {64,63,65,11,17,19,23,29,31,37,41,43,47};
struct Filter {
 int mod;
 std::vector<U> masks;
};
std::vector<Filter> filters(const Z &a,const Z &b,const Z &c) {
 std::vector<Filter> out;
 for(int p:primes) {
  int A=mpz_fdiv_ui(a.get_mpz_t(),p),B=mpz_fdiv_ui(b.get_mpz_t(),p),C=mpz_fdiv_ui(c.get_mpz_t(),p);
  std::vector<int> sq(p),ok(p);
  for(int x=0;x<p;x++)sq[x*x%p]=1;
  for(int x=0;x<p;x++)ok[x]=sq[(1+A*x)%p*((1+B*x)%p)%p*((1+C*x)%p)%p];
  std::vector<U> m(p);
  for(int j=0;j<p;j++)for(int h=0;h<64;h++)m[j]|=U(ok[(j+h)%p])<<h;
  out.push_back({p,m});
 }
 return out;
}
int main(int argc,char**argv) {
 if(argc!=4)return 1;
 int K0=std::atoi(argv[1]),K=std::atoi(argv[2]),X=std::atoi(argv[3]);unsigned long long candidates=0;
 for(int k=K0;k<=K;k++) {
  const Z a=1,b=k+4,c=Z(k+3)*(k+3);std::vector<int> found;
  auto fl=filters(a,b,c);
  for(int lo=1;lo<=X;lo+=64){
   U mask=~U(0);
   for(std::size_t j=0;j<fl.size()&&mask;j++)mask &= fl[j].masks[lo%fl[j].mod];
   while(mask){
    int z=__builtin_ctzll(mask),x=lo+z;mask&=mask-1;
    if(x>X||x==k+1||4*x==k)continue;
    candidates++;Z val=(a*x+1)*(b*x+1)*(c*x+1);
    if(mpz_perfect_square_p(val.get_mpz_t())) found.push_back(x);
   }
  }
  if(!found.empty()){
   std::cout<<k;
   for(int x:found)std::cout<<" "<<x;
   std::cout<<std::endl;
  }
 }
 std::cerr<<"Exact tests on nonuniversal sieve survivors "<<candidates<<std::endl;
}
