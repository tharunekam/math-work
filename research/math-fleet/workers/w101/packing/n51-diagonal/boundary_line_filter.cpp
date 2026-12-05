#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <sstream>
#include <vector>
using M=std::uint64_t;
constexpr int MaxSide=256;
struct Line { M tiles; int count,extras; };
static M lowbit(M x){return x&-x;}
static int label(M one){return std::countr_zero(one)+1;}

struct BoardChecks {
  int side;
  M inv;
  std::vector<Line> lines;
  std::vector<M> labels;
  std::bitset<MaxSide+1> spans(M bits) const {
    std::bitset<MaxSide+1> available(1);
    for(;bits;bits&=bits-1){int k=label(bits);available|=(available<<k)|(available<<(k+1));}
    return available;
  }
  void make(M bits,M selected,int sum,int count){
    if(sum<=side && side<=sum+count)lines.push_back({selected,count,side-sum});
    while(bits){
      M bit=lowbit(bits);int k=label(bit);
      if(sum+k>side)break;
      bits^=bit;make(bits,selected|bit,sum+k,count+1);
    }
  }
  bool quick(){
    if(!inv || side<=std::bit_width(inv) || side>MaxSide) return false;
    auto all=spans(inv);if(!all[side])return false;
    for(M v=inv;v;v&=v-1){
      M kbit=lowbit(v);int k=label(kbit);
      auto other=spans(inv^kbit);
      if(!other[side-k]||!other[side-k-1])return false;
      labels.push_back(kbit);
    }
    make(inv,0,0,0);
    int minC=100,maxC=0,perimeter=0;
    for(auto l:lines){minC=std::min(minC,l.count);maxC=std::max(maxC,l.count);}
    for(M bit:labels)perimeter+=2*label(bit)+1;
    // Every horizontal/vertical line uses a count between minC and maxC.
    if(perimeter<2*side*minC || perimeter>2*side*maxC)return false;
    // We need no unique-count obstruction for this replay.
    return true;
  }
  bool crosses(){
    // At a cell of k, its row and column share only k. Its two selected
    // extensions at that intersection must be complementary.
    for(M k:labels){
      bool found=false;
      for(const Line& a:lines){
        if(!(a.tiles&k)||a.extras==a.count)continue;
        for(const Line& b:lines){
          if((a.tiles&b.tiles)==k && b.extras>0){found=true;break;}
        }
        if(found)break;
      }
      if(!found)return false;
    }
    return true;
  }
  static bool two(const Line& a,int x,int y){return x+y<=a.extras && a.extras<=x+y+a.count-2;}
  static bool orientations(const Line& b,const Line& t,const Line& l,const Line& r){
    for(int v=0;v<16;++v){
      const int bl=v&1,br=(v>>1)&1,tl=(v>>2)&1,tr=v>>3;
      if(two(b,bl,br)&&two(t,tl,tr)&&two(l,1-bl,1-tl)&&two(r,1-br,1-tr))return true;
    }
    return false;
  }
  bool boundary(std::uint64_t budget){
    // Unit-thickness opposite border rows (or columns) can share a tile only
    // if its extent is the full side. Such cases are deliberately passed.
    if(side<=std::bit_width(inv)+1)return true;
    std::uint64_t steps=0;
    for(std::size_t i=0;i<lines.size();++i){
      const auto& b=lines[i];
      for(std::size_t j=i+1;j<lines.size();++j){
        const auto& t=lines[j];if(b.tiles&t.tiles)continue;
        if(++steps>budget)return true;
        std::vector<const Line*> transverse;
        for(const auto& l:lines){
          if(++steps>budget)return true;
          if(std::popcount(l.tiles&b.tiles)==1 && std::popcount(l.tiles&t.tiles)==1)transverse.push_back(&l);
        }
        for(std::size_t x=0;x<transverse.size();++x)for(std::size_t y=0;y<x;++y){
          if(++steps>budget)return true;
          const auto& l=*transverse[x];const auto& r=*transverse[y];
          if(!(l.tiles&r.tiles)&&orientations(b,t,l,r))return true;
        }
      }
    }
    return false;
  }
};
int main(){
  std::string input;
  while(std::getline(std::cin,input)){
    if(input.empty())continue;
    std::istringstream str(input);int s;M mask;std::uint64_t budget;
    str>>s>>std::hex>>mask>>std::dec>>budget;
    if(!str||s<=0||s>MaxSide||!mask)return 2;
    BoardChecks test{s,mask};
    if(!test.quick())std::cout<<"length\n";
    else if(!test.crosses())std::cout<<"cross\n";
    else if(!test.boundary(budget))std::cout<<"border\n";
    else std::cout<<"passed\n";
  }
  return 0;
}
