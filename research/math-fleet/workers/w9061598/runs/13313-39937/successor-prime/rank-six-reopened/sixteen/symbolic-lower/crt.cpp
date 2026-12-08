#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using Predicate = std::vector<unsigned char>;
constexpr std::array<unsigned,30> primes{5,7,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137};

Predicate allowed(unsigned p){
 Predicate square(p), pass(p);
 for(unsigned i=1;i<p;i++)square[(i*i)%p]=1;
 for(unsigned k=0;k<p;k++){
  const U r=(13313+39936ULL*k)%p, q=(26626*r+p-1)%p;
  pass[k]=r!=0&&square[q];
 }
 return pass;
}
struct Wheel{
 U M=1; Predicate entries;
 Wheel(unsigned begin,unsigned end){
  for(unsigned i=begin;i<end;i++)M*=primes[i];
  entries.assign(M,1);
  for(unsigned i=begin;i<end;i++){
   auto tab=allowed(primes[i]);
   for(U k=0;k<M;k++)if(!tab[k%primes[i]])entries[k]=0;
  }
 }
 bool test(U k)const{return entries[k%M];}
};
struct Report{
 std::array<U,9> counts{};
 std::vector<U> survivors,hits;
};
Report sweep(U lo,U hi,bool verbose){
 std::vector<U> bases{0};U M=1;
 for(unsigned i=0;i<8;i++){
  const unsigned p=primes[i];
  auto tab=allowed(p);std::vector<U> next;
  for(U b:bases)for(unsigned t=0;t<p;t++)if(tab[(b+M*t)%p])next.push_back(b+M*t);
  M*=p;bases.swap(next);
 }
 if(M!=2571288335ULL||bases.size()!=2027025)throw std::runtime_error("wheel-8");
 const auto nine=allowed(37);std::array<std::vector<unsigned>,37> choices;
 for(unsigned r=0;r<37;r++)for(unsigned t=0;t<37;t++)if(nine[(r+(M%37)*t)%37])choices[r].push_back(t);
 const U period=M*37;const std::array<Wheel,7> filters{Wheel(9,12),Wheel(12,15),Wheel(15,18),Wheel(18,21),Wheel(21,24),Wheel(24,27),Wheel(27,30)};
 const mpz_class C=((mpz_class(1)<<3328)+1)/(((mpz_class(1)<<256)+1)*13313*39937);
 Report out;
 for(U b:bases)for(unsigned t:choices[b%37]){
  const U residue=b+M*t;
  U first=residue;
  if(first<lo)first+=((lo-first+period-1)/period)*period;
  for(U k=first;k<=hi;k+=period){
   out.counts[0]++;
   unsigned i=0;
   while(i<filters.size()&&filters[i].test(k)){i++;out.counts[i]++;}
   if(i!=filters.size())continue;
   out.survivors.push_back(k);
   const U r=13313+39936*k;const U rem=mpz_fdiv_ui(C.get_mpz_t(),r);
   if(verbose)std::cout<<"candidate "<<k<<" "<<r<<" "<<rem<<"\n";
   if(rem==0)out.hits.push_back(k);
  }
 }
 return out;
}
int main(){
 const U lo=112770423362ULL,hi=555135766951ULL;
 const auto calibration=sweep(lo,lo+250000,false);
 std::vector<U> naive;
 for(U k=lo;k<=lo+250000;k++){
  bool ok=true;for(unsigned p:primes){const U r=(13313+39936*k)%p,q=(26626*r-1+p)%p;bool qr=false;for(unsigned u=1;u<p;u++)if(u*u%p==q){qr=true;break;}if(!r||!qr){ok=false;break;}}
  if(ok)naive.push_back(k);
 }
 if(naive!=calibration.survivors)return 2;
 const auto all=sweep(lo,hi,true);
 std::cout<<"closed "<<lo<<" "<<hi<<"\n";
 for(auto v:all.counts)std::cout<<v<<" ";std::cout<<"\nsurvivors "<<all.survivors.size()<<" hits "<<all.hits.size()<<"\n";
 return all.hits.empty()?0:3;
}
