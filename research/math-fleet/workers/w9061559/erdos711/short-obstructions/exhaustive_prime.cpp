// Exhaust all offsets of the non-prime rows, with a universal test for one independent prime.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
using Mask=std::uint64_t;
using Count=std::uint64_t;
struct Matcher {
  std::array<Mask,32> masks{};
  std::array<int,64> owner{};
  std::array<int,32> point{};
  Mask used=0, seen=0;
  bool augment(int d){
    Mask candidates=masks[d]&~seen;
    if(Mask fresh=candidates&~used){int t=std::countr_zero(fresh);used|=Mask(1)<<t;owner[t]=d;point[d]=t;return true;}
    while ((candidates &= ~seen)!=0){int t=std::countr_zero(candidates);seen|=Mask(1)<<t;if(augment(owner[t])){owner[t]=d;point[d]=t;return true;}}
    return false;
  }
};
struct Verifier {
  int n,width,p=0;
  Count period=1, calls=0, singletons=0;
  Mask masks[64][32][32]{};
  Verifier(int n_,int w):n(n_),width(w){
    if(n<3 || n>30 || w<1 || w>63)throw std::invalid_argument("outside verified bit range");
    for(int d=n;d>n/2;--d){bool prime=true;for(int j=2;j*j<=d;j++)if(d%j==0)prime=false;if(prime){p=d;break;}}
    if(!p)throw std::logic_error("no free prime");
    for(int d=1;d<=n;d++)if(d!=p)period=std::lcm(period,Count(d));
    for(int w0=1;w0<=width;w0++)for(int d=1;d<=n;d++)for(int t=1;t<=w0;t++)masks[w0][d][(d-t%d)%d] |= Mask(1)<<(t-1);
  }
  // For each base row residue at m, check whether every residue of p can be added.
  // Repeatedly expose matched points whose row can move to an already exposable point.
  bool all_phases(Count m,int w){
    ++calls;if(w<n)return false;
    Matcher g;
    for(int d=n;d>=1;d--)if(d!=p){g.masks[d]=masks[w][d][m%d];g.seen=0;if(!g.augment(d))return false;}
    Mask exposed=((Mask(1)<<w)-1)^g.used;
    unsigned remain=((1U<<(n+1))-2) & ~(1U<<p);
    Mask previous;
    do {previous=exposed;unsigned active=remain;
      while(active){int d=std::countr_zero(active);active&=active-1;if(g.masks[d]&exposed){remain^=1U<<d;exposed|=Mask(1)<<g.point[d];}}
    }while(previous!=exposed && remain);
    if(!remain)return true;
    for(int r=0;r<p;r++)if(!(exposed&masks[w][p][r]))return false;
    return true;
  }
  // Offsets [m,m+size) share the slots [m+size,m+width]. A universal matching in
  // this common window certifies the block; otherwise split into two disjoint blocks.
  bool block(Count m,int size){
    if(size==1)++singletons;
    if(all_phases(m+size-1,width-size+1))return true;
    if(size==1){std::cout<<"counterexample base="<<m<<'\n';return false;}
    int half=size/2;return block(m,half) && block(m+half,size-half);
  }
};
int main(int argc,char**argv){
 if(argc<3||argc>5)return 2;Verifier check(std::atoi(argv[1]),std::atoi(argv[2]));
 Count start=argc>=4?std::strtoull(argv[3],nullptr,10):0,stop=argc==5?std::strtoull(argv[4],nullptr,10):check.period;
 if(stop>check.period || start>=stop)return 2;
 for(Count m=start;m<stop;){int b=std::min<Count>(16,stop-m);if(!check.block(m,b))return 1;m+=b;}
 std::cout<<"verified n="<<check.n<<" slots="<<check.width<<" prime="<<check.p<<" base_period="<<check.period<<" first="<<start<<" stop="<<stop<<" block_checks="<<check.calls<<" singleton_checks="<<check.singletons<<'\n';
}
