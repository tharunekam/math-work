#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using Word = std::uint64_t;
struct Place {
  int prime;
  std::array<int,6> basis;
  std::array<int,5> coeff;
  std::vector<Word> table;
};

int mod(long long x,int p) { int y = x % p; return y < 0 ? y+p : y; }

int main(int argc,char**argv) {
  if(argc!=3) return 2;
  const int bound=std::stoi(argv[1]),den=std::stoi(argv[2]);
  const int side=2*bound+1, words=(side*side+63)/64;
  std::vector<Place> places;
  Place f;
  while(std::cin>>f.prime) {
    for(auto&z:f.basis) std::cin>>z;
    for(auto&z:f.coeff) std::cin>>z;
    int p=f.prime;
    if(den%p==0) continue;
    std::vector<bool> square(p),legal(p);
    for(int x=0;x<p;x++) square[(x*x)%p]=true;
    for(int x=0;x<p;x++) {
      auto [a1,a2,a3,a4,a6]=f.coeff;
      long long t=(a1*x+a3)%p;
      legal[(den*x)%p]=square[mod(t*t+4LL*(((x+a2)*x+a4)*x+a6),p)];
    }
    f.table.assign(p*words,0);
    for(int offset=0;offset<p;offset++)
      for(int h=0;h<side*side;h++) {
        int u=h/side-bound,v=h%side-bound;
        if(legal[mod(offset+u*f.basis[4]+v*f.basis[5],p)])
          f.table[offset*words+h/64]|=Word(1)<<(h%64);
      }
    places.push_back(f);
  }
  if(places.size()<35) return 3;
  std::vector<Word> bits(words);
  long long candidates=0;
  for(int a=-bound;a<=bound;a++) for(int b=-bound;b<=bound;b++)
    for(int c=-bound;c<=bound;c++) for(int d=-bound;d<=bound;d++) {
      std::fill(bits.begin(),bits.end(),~Word(0));
      for(const auto&pl:places) {
        int offset=mod(a*pl.basis[0]+b*pl.basis[1]+c*pl.basis[2]+d*pl.basis[3],pl.prime);
        Word any=0;
        const Word* allowed=pl.table.data()+offset*words;
        for(int i=0;i<words;i++) any|=(bits[i]&=allowed[i]);
        if(!any) break;
      }
      for(int i=0;i<words;i++) while(bits[i]) {
        int h=64*i+std::countr_zero(bits[i]); bits[i]&=bits[i]-1;
        int e=h/side-bound,g=h%side-bound;
        int common=den;
        for(int n:{a,b,c,d,e,g}) common=std::gcd(common,n);
        if(common!=1) continue;
        ++candidates;
        std::cout<<"["<<den<<",["<<a<<","<<b<<","<<c<<","<<d<<","<<e<<","<<g<<"]]\n";
      }
    }
  std::cerr<<"B "<<bound<<" denominator "<<den<<" places "<<places.size()
           <<" primitive candidates "<<candidates<<"\n";
}
