// Sieve n/q^2 on the five-factor genus-two curve in a marked-square coordinate.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <vector>
using Word=std::uint64_t;
bool prime(int p){for(int d=2;d<=p/d;++d)if(p%d==0)return false;return true;}
struct Good{int p,scale;std::array<int,5>roots;std::vector<bool>sq;};
int main(int argc,char**argv){
 if(argc!=4)return 2;int H=std::stoi(argv[1]),Q=std::stoi(argv[2]),np=std::stoi(argv[3]);if(H<1||Q<1||np<1)return 2;
 int id;mpz_class den;std::array<mpz_class,5> roots;
 while(std::cin>>id>>den){
  for(auto&r:roots)std::cin>>r;std::vector<Good> gs;for(int p=11;int(gs.size())<np;++p)if(prime(p)){
   int d=mpz_fdiv_ui(den.get_mpz_t(),p);if(!d)continue;Good g;g.p=p;g.scale=d*d%p;g.sq.resize(p);for(int i=0;i<p;++i)g.sq[i*i%p]=true;
   for(int j=0;j<5;++j){int r=mpz_fdiv_ui(roots[j].get_mpz_t(),p);g.roots[j]=r*r%p;}std::array<int,5>unique=g.roots;std::sort(unique.begin(),unique.end());
   if(std::adjacent_find(unique.begin(),unique.end())!=unique.end())continue;gs.push_back(g);
  }
  Word totalSquared=0,hit=0;std::array<mpz_class,5> rhs;for(int j=0;j<5;++j)rhs[j]=roots[j]*roots[j];mpz_class D=den*den;
  int width=2*H+1,nwords=(width+63)/64;
  for(int q=1;q<=Q;++q){
   std::vector<Word> live(nwords,~Word(0));if(width%64)live.back()=(Word(1)<<(width%64))-1;live[H/64]&=~(Word(1)<<(H%64));
   for(const auto &g:gs){int p=g.p,q2=(q%p)*(q%p)%p;if(!q2)continue;std::vector<std::uint8_t>bits(p);
    for(int r=0;r<p;++r){int ff=1;for(int a:g.roots)ff=ff*((r*g.scale+a*q2)%p)%p;bits[r]=g.sq[ff];}
    Word z=0;for(int h=0;h<64;++h)z|=Word(bits[h%p])<<h;std::vector<Word>mask(p);
    for(int r=0;r<p;++r){mask[r]=z;z=(z>>1)|(Word(bits[(r+64)%p])<<63);}
    int r=(p-H%p)%p;bool any=false;for(auto &v:live){v&=mask[r];any|=v!=0;r=(r+64)%p;}if(!any)break;
   }
   for(int w=0;w<nwords;++w)while(live[w]){
    int h=64*w+__builtin_ctzll(live[w])-H;live[w]&=live[w]-1;if(std::gcd(std::abs(h),q)!=1)continue;
    ++totalSquared;mpz_class f=1;for(auto &a:rhs)f*=D*h+a*(q*q);if(f<0||!mpz_perfect_square_p(f.get_mpz_t()))continue;
    std::cout<<"hit "<<id<<" "<<h<<" "<<q<<"\n";++hit;
   }
  }
  std::cout<<"summary "<<id<<" "<<totalSquared<<" "<<hit<<"\n";
 }
 return 0;
}
