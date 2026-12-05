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
 const int K=std::atoi(argv[1]),N=std::atoi(argv[2]),X=std::atoi(argv[3]);
 unsigned long long triples=0,candidates=0,marks=0;
 std::array<unsigned long long,7> hist{};
 std::vector<int> best;
 for(int k=-3;k<=K;k++) {
  std::vector<Z> seq{0,1};
  for(int j=2;j<=N;j++)seq.push_back((k+2)*seq[j-1]-seq[j-2]+2);
  for(int m=1;m<N;m++)for(int n=m+1;m+n<=N;n++) {
   if(std::gcd(m,n)!=1)continue;
   const Z &a=seq[m],&b=seq[n],&c=seq[m+n];
   if(!(a>0&&a<b&&b<c))continue;
   Z S=a+b+c,B=a*b+a*c+b*c,C=a*b*c;
   if(S*S-4*B!=k*C)abort();
   triples++; std::vector<int> found;
   auto fl=filters(a,b,c);
   for(int lo=1;lo<=X;lo+=64){
    U mask=~U(0);
    for(std::size_t j=0;j<fl.size()&&mask;j++)mask &= fl[j].masks[lo%fl[j].mod];
    while(mask){
     int z=__builtin_ctzll(mask),x=lo+z;mask&=mask-1;
     if(x>X)continue;
     candidates++;
     Z val=(a*x+1)*(b*x+1)*(c*x+1);
     if(mpz_perfect_square_p(val.get_mpz_t()))found.push_back(x);
    }
   }
   marks+=found.size();hist[std::min<std::size_t>(found.size(),6)]++;
   if(found.size()>=3 || found.size()>best.size()){
    std::cout<<"model "<<k<<" "<<m<<" "<<n<<" "<<a<<" "<<b<<" "<<c<<" marks";
    for(int x:found)std::cout<<" "<<x;
    std::cout<<std::endl;
   }
   if(found.size()>best.size())best=found;
  }
 }
 std::cout<<"TOTAL "<<triples<<" "<<candidates<<" "<<marks<<" histogram";
 for(auto it:hist)std::cout<<" "<<it;
 std::cout<<std::endl;
}
