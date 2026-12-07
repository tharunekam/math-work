#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint64_t;
struct Mark {int k,x,y,w,h;};

struct Search {
  static constexpr int width=58, height=34;
  std::array<int,width> floor{};
  std::vector<Mark> placed;
  std::uint64_t nodes=0, budget;
  bool partial=false;

  explicit Search(std::uint64_t limit) : budget(limit) {
    std::fill(floor.begin()+32,floor.end(),1);
  }

  static Mask spans(Mask labels) {
    Mask bits=1;
    while (labels) {
      const int k=std::countr_zero(labels)+1;
      labels &= labels-1;
      bits |= (bits<<k)|(bits<<(k+1));
    }
    return bits;
  }
  static bool possible(Mask spans,int length) {
    return (spans>>length)&1;
  }

  bool gap(Mask sums,int& x,int& level,int& span) const {
    level=height;
    span=width+1;
    std::array<int,width> starts{},depths{};
    int count=0;
    for (int col=0;col<=width;++col) {
      const int depth=col<width ? height-floor[col] : 0;
      if (!possible(sums,depth)) return false;
      int start=col;
      while (count && depths[count-1]>depth) {
        --count;
        start=starts[count];
        if (!possible(sums,col-start)) return false;
      }
      if (depth && (!count || depths[count-1]<depth)) {
        depths[count]=depth;
        starts[count++]=start;
      }
    }
    for (int left=0;left<width;) {
      int end=left+1;
      while (end<width && floor[end]==floor[left]) ++end;
      if (floor[left]<height && (floor[left]<level || (floor[left]==level && end-left<span))) {
        level=floor[left];x=left;span=end-left;
      }
      left=end;
    }
    return level<height;
  }

  bool dfs(Mask labels) {
    if (nodes>=budget) {partial=true;return false;}
    ++nodes;
    if (!labels) return std::all_of(floor.begin(),floor.end(),[](int y){return y==height;});
    const Mask sums=spans(labels);
    int x=0,y=0,span=0;
    if (!gap(sums,x,y,span)) return false;
    for (Mask rest=labels;rest;rest&=rest-1) {
      const int k=std::countr_zero(rest)+1;
      const Mask next=labels & ~(Mask{1}<<(k-1));
      const Mask nextSpans=spans(next);
      for (int turn=0;turn<2;++turn) {
        const int w=k+turn,h=k+1-turn,top=y+h;
        if(w>span || top>height) continue;
        if(!possible(nextSpans,span-w) || !possible(nextSpans,height-top)) continue;
        std::fill_n(floor.begin()+x,w,top);
        placed.push_back({k,x,y,w,h});
        if(dfs(next)) return true;
        placed.pop_back();
        std::fill_n(floor.begin()+x,w,y);
        if(partial) return false;
      }
    }
    return false;
  }
};

int main(int argc,char** argv) {
  if(argc!=2) return 2;
  const std::uint64_t budget=std::stoull(argv[1]);
  Mask labels;
  while(std::cin>>std::hex>>labels) {
    int area=0;
    for(Mask rest=labels;rest;rest&=rest-1) {
      const int k=std::countr_zero(rest)+1;
      if(k<3 || k>32 || k==25 || k==26) return 2;
      area+=k*(k+1);
    }
    if(area!=1946) return 2;
    Search s(budget);
    const bool found=s.dfs(labels);
    std::cout<<std::hex<<labels<<std::dec<<" "<<(found?"witness":s.partial?"partial":"exhausted")
             <<" "<<s.nodes;
    if(found) for(const auto& p:s.placed)
      std::cout<<" "<<p.k<<","<<68+p.x<<","<<92+p.y<<","<<p.w<<","<<p.h;
    std::cout<<"\n";
  }
}
