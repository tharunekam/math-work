#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <vector>
#include <unordered_set>

using Mask = std::uint64_t;
constexpr int maxSide = 176;
struct Board {
  int side = 0;
  std::array<int, maxSide> height{};
  int firstCorner = 0;
};
struct Placement { int board, k, x, y, width, height; };
struct Gap { int board = -1, x = 0, y = 0, width = 0; };
struct Move { int k, width, height, score; };
// Necessary region geometry and area conditions for skyline states.
// Each tile must fit entirely between consecutive full-height columns.
struct RegionFit { int area, limit; };

static std::vector<RegionFit> region_fits(const std::vector<Board>& boards) {
  std::vector<RegionFit> regions;
  for (const Board& board : boards) {
    std::array<int,maxSide> starts{}, heights{};
    int used = 0, area = 0, limit = 0;
    for (int x = 0; x <= board.side; ++x) {
      const int height = x < board.side ? board.side-board.height[x] : 0;
      int start = x;
      while (used && heights[used-1] > height) {
        --used;
        start = starts[used];
        const int width = x-start, h = heights[used];
        // The (k,k+1) box may be rotated. A square box loses one unit.
        limit = std::max(limit, std::min(width,h) - (width == h));
      }
      if (height && (!used || heights[used-1] < height)) {
        starts[used] = start;
        heights[used++] = height;
      }
      area += height;
      if (!height && area) {
        regions.push_back({area,limit});
        area=0;
        limit=0;
      }
    }
  }
  return regions;
}

static bool fit_area_possible(const std::vector<Board>& boards, Mask left) {
  const auto regions = region_fits(boards);
  int largest_limit = 0;
  for (const auto& r : regions) largest_limit = std::max(largest_limit,r.limit);
  if (left && static_cast<int>(std::bit_width(left)) > largest_limit) return false;
  for (std::size_t i=0; i<regions.size(); ++i) {
    const auto r = regions[i];
    int other = 0, required = 0, available = 0;
    for (std::size_t j=0; j<regions.size(); ++j)
      if (j != i) other=std::max(other,regions[j].limit);
    const int cutoff=std::min(r.limit,other);
    Mask possible = 0;
    for (Mask bits=left; bits; bits&=bits-1) {
      const int k=std::countr_zero(bits)+1, area=k*(k+1);
      if (k>other) required+=area;
      if (k<=cutoff) {
        possible |= Mask{1}<<(k-1);
        available += area;
      }
    }
    if (r.area<required || r.area-required>available || (r.area&1)) return false;
    // An optional subset sums to A exactly when its complement sums to total-A.
    const int target=std::min(r.area-required,available-(r.area-required))/2;
    if (!target) continue;
    constexpr int words=(maxSide*maxSide/2)/64+1;
    std::array<Mask,words> reachable;
    const int last=target/64;
    std::fill_n(reachable.begin(),last+1,Mask{0});
    reachable[0]=1;
    int filled=0;
    const Mask bit=Mask{1}<<(target%64);
    for (Mask bits=possible; bits && !(reachable[last]&bit); bits&=bits-1) {
      const int k=std::countr_zero(bits)+1;
      const int a=k*(k+1)/2;
      if (a>target) continue;
      const int shift=a/64, offset=a%64;
      filled=std::min(filled+a,target);
      for (int word=filled/64; word>=shift; --word) {
        Mask shifted=reachable[word-shift]<<offset;
        if (offset && word>shift) shifted |= reachable[word-shift-1]>>(64-offset);
        reachable[word] |= shifted;
      }
    }
    if (!(reachable[last]&bit)) return false;
    // For exactly two regions the second exact subset is the first's complement.
    if (regions.size()==2) break;
  }
  return true;
}

// For every remaining row interval and every column, the intersecting
// tile widths/heights must add exactly to the length of that interval.
struct LineInventory {
  Mask left, shortSums;
  std::array<std::bitset<maxSide+1>,52> sums{};
  int built=0;
  LineInventory(Mask remaining, Mask shortWidths) : left(remaining),shortSums(shortWidths) {
    sums[0].set(0);
  }
  bool possible(int length,int shortLimit,int longLimit) {
    if (length<64 && !(shortSums & (Mask{1}<<length))) return false;
    const int a=std::min(shortLimit,51), b=std::min(longLimit,51);
    const int common=std::min(a,b);
    while (built<common) {
      const int k=++built;
      const auto& before=sums[k-1];
      sums[k]=before;
      if (left & (Mask{1}<<(k-1))) sums[k] |= (before<<k)|(before<<(k+1));
    }
    if (sums[common][length]) return true;
    // In any bounding box, the two orientation limits differ by at most one.
    // Taking their respective maxima over boxes preserves that inequality.
    if (a==b || !(left & (Mask{1}<<common))) return false;
    const int width=common+(a>b ? 1:2);
    return length>=width && sums[common][length-width];
  }
};

static bool all_lines_possible(const std::vector<Board>& boards,Mask left,Mask shortWidths) {
  LineInventory inventory(left,shortWidths);
  for (const auto& board:boards) {
    const int side=board.side;
    std::array<int,maxSide> starts{}, heights{}, vshort{}, vlong{};
    struct Closed {int left,shortLimit,longLimit;};
    std::array<Closed,maxSide> closed{};
    int stackSize=0, closedSize=0;
    for (int x=0;x<=side;++x) {
      const int height=x<side ? side-board.height[x] : 0;
      int start=x;
      while (stackSize && heights[stackSize-1]>height) {
        --stackSize;
        start=starts[stackSize];
        const int h=heights[stackSize], width=x-start;
        const int ownShort=std::min(width,h-1), ownLong=std::min(width-1,h);
        int shortLimit=ownShort, longLimit=ownLong;
        while (closedSize && closed[closedSize-1].left>=start) {
          const auto c=closed[--closedSize];
          shortLimit=std::max(shortLimit,c.shortLimit);
          longLimit=std::max(longLimit,c.longLimit);
        }
        closed[closedSize++]={start,shortLimit,longLimit};
        if (!inventory.possible(width,shortLimit,longLimit)) return false;
        for (int col=start;col<x;++col) {
          vshort[col]=std::max(vshort[col],ownLong);
          vlong[col]=std::max(vlong[col],ownShort);
        }
      }
      if (height && (!stackSize || heights[stackSize-1]<height)) {
        starts[stackSize]=start;
        heights[stackSize++]=height;
      }
    }
    for (int x=0;x<side;++x) {
      const int height=side-board.height[x];
      if (height && !inventory.possible(height,vshort[x],vlong[x])) return false;
    }
  }
  return true;
}

// Histogram boxes are maximal empty rectangles extending to the top edge.
// A cell accepts label k exactly when it lies in one of these boxes able to
// fit k by k+1 in some orientation. Sum cells with capacity <= k globally.
enum class CapacityResult { possible, size, corner };

static CapacityResult capacity_test(const std::vector<Board>& boards,Mask left) {
  const int maximum=static_cast<int>(std::bit_width(left));
  std::array<int,52> cells{}, corners{};
  for (const auto& b:boards) {
    const int side=b.side, first=b.firstCorner?b.firstCorner:maximum;
    const bool distinct=maximum+1<side;
    if (!b.firstCorner && std::all_of(b.height.begin(),b.height.begin()+side,[](int y){return y==0;})) {
      const int cap=std::min(maximum,side-1);
      cells[cap]+=side*side;
      if (distinct) corners[cap]+=4;
      continue;
    }
    struct Box {int start,end,height,next;};
    std::array<Box,maxSide> boxes;
    std::array<int,52> head;
    head.fill(-1);
    std::array<int,maxSide> starts{}, heights{}, covered{};
    std::array<int,4> cornerLimit{};
    int used=0,boxCount=0;
    for (int x=0;x<=side;++x) {
      const int height=x<side?side-b.height[x]:0;
      int start=x;
      while (used && heights[used-1]>height) {
        --used;
        start=starts[used];
        const int h=heights[used], w=x-start;
        const int cap=std::min(maximum,std::min(w,h)-(w==h));
        boxes[boxCount]={start,x,h,head[cap]};
        head[cap]=boxCount++;
        if (start==0) {
          cornerLimit[0]=std::max(cornerLimit[0],cap);
          if (h==side) cornerLimit[1]=std::max(cornerLimit[1],cap);
        }
        if (x==side) {
          cornerLimit[2]=std::max(cornerLimit[2],cap);
          if (h==side) cornerLimit[3]=std::max(cornerLimit[3],cap);
        }
      }
      if (height && (!used || heights[used-1]<height)) {
        heights[used]=height;
        starts[used++]=start;
      }
    }
    if (distinct) {
      if(b.height[0]<side) ++corners[std::min(first,cornerLimit[0])];
      if(b.height[0]==0) ++corners[std::min(first,cornerLimit[1])];
      if(b.height[side-1]<side) ++corners[std::min(first,cornerLimit[2])];
      if(b.height[side-1]==0) ++corners[std::min(first,cornerLimit[3])];
    }
    for(int cap=maximum;cap>=0;--cap) {
      for(int i=head[cap];i!=-1;i=boxes[i].next) {
        const Box& box=boxes[i];
        for(int col=box.start;col<box.end;++col) if(covered[col]<box.height) {
          cells[cap]+=box.height-covered[col];
          covered[col]=box.height;
        }
      }
    }
  }
  int cornerDemand=0, count=0, cellDemand=0, area=0;
  for(int k=0;k<=maximum;++k) {
    if(k && (left & (Mask{1}<<(k-1)))) {++count;area+=k*(k+1);}
    cornerDemand+=corners[k];
    cellDemand+=cells[k];
    if(cornerDemand>count) return CapacityResult::corner;
    if(cellDemand>area) return CapacityResult::size;
  }
  return CapacityResult::possible;
}

struct Search {
  std::vector<Board> boards;
  std::vector<Placement> placed;
  std::vector<int> path, restart, next, fixedPrefix;
  std::uint64_t nodes = 0, budget;
  int first;
  std::uint64_t fitChecks=0, fitCuts=0, lineChecks=0, lineCuts=0, sizeCuts=0, cornerCuts=0;
  bool found = false, stopped = false, harvest = false;
  std::unordered_set<Mask> harvested;

  Search(std::vector<int> sides, std::uint64_t limit, int fixed)
      : budget(limit), first(fixed) {
    for (int s : sides) { Board b; b.side = s; boards.push_back(b); }
  }
  static std::uint64_t shortSums(Mask left) {
    std::uint64_t bits = 1;
    while (left && bits != ~std::uint64_t{0}) {
      int k = std::countr_zero(left) + 1;
      left &= left - 1;
      bits |= (bits << k) | (bits << (k+1));
    }
    return bits;
  }
  static bool possibly(int distance, std::uint64_t sums) {
    return distance >= 64 || ((sums >> distance) & 1);
  }
  bool chooseGap(std::uint64_t sums, Gap &best) const {
    for (std::size_t id=0; id<boards.size(); ++id) {
      const auto &b = boards[id];
      const int level = *std::min_element(b.height.begin(), b.height.begin()+b.side);
      if (level == b.side) continue;
      for (int x=0; x<b.side;) {
        const int y=b.height[x];
        int end=x+1;
        while (end<b.side && b.height[end]==y) ++end;
        if (!possibly(b.side-y, sums)) return false;
        if (y==level) {
          if (!possibly(end-x,sums)) return false;
          if (best.board<0 || end-x<best.width)
            best={static_cast<int>(id),x,y,end-x};
        }
        x=end;
      }
    }
    return true;
  }
  void dfs(Mask left, bool resuming) {
    if (found || stopped) return;
    if (!resuming && nodes >= budget) { next=path; stopped=true; return; }
    ++nodes;
    if (harvest && std::all_of(boards[0].height.begin(),boards[0].height.begin()+126,
                              [](int level){return level==126;})) {
      const Mask used=((Mask{1}<<51)-1)^left;
      if (harvested.insert(used).second) {
        std::cout<<"square "<<std::hex<<used<<std::dec;
        for(const auto& p:placed) {
          if(p.board!=0) {std::cerr<<"unexpected occupied second board\\n";std::exit(3);}
          std::cout<<" "<<p.k<<","<<p.x<<","<<p.y<<","<<p.width<<","<<p.height;
        }
        std::cout<<"\n";
      }
      return;
    }
    if (!left) {
      for (const auto &b:boards)
        for(int x=0;x<b.side;++x) if(b.height[x]!=b.side) return;
      found=true; return;
    }
    const auto sums=shortSums(left);
    Gap gap;
    if(!chooseGap(sums,gap) || gap.board<0) return;
    switch (capacity_test(boards,left)) {
      case CapacityResult::corner: ++cornerCuts; return;
      case CapacityResult::size: ++sizeCuts; return;
      case CapacityResult::possible: break;
    }
    ++lineChecks;
    if (!all_lines_possible(boards,left,sums)) { ++lineCuts; return; }
    if (boards.size() == 1 || placed.size() >= 7) {
      ++fitChecks;
      if (!fit_area_possible(boards,left)) { ++fitCuts; return; }
    }
    auto &b=boards[gap.board];
    const bool empty=b.firstCorner==0;
    std::vector<Move> moves;
    for(Mask bits=left;bits;bits &= bits-1) {
      const int k=std::countr_zero(bits)+1;
      if(placed.empty() && first && k!=first) continue;
      for(int turn=0;turn<2;++turn) {
        if(empty && turn==0) continue;
        const int w=k+turn,h=k+1-turn;
        if(w>gap.width || gap.y+h>b.side) continue;
        const int right=gap.x+w, top=gap.y+h;
        const bool corner=(gap.x==0 || right==b.side) && (gap.y==0 || top==b.side);
        if(!empty && corner && k>b.firstCorner) continue;
        const int score=(w==gap.width)*1000+(top==b.side)*700
           +(gap.x>0 && b.height[gap.x-1]==top)*400
           +(right<b.side && b.height[right]==top)*400+k*2+turn;
        moves.push_back({k,w,h,score});
      }
    }
    std::sort(moves.begin(),moves.end(),[](const Move &a,const Move &c){return a.score>c.score;});
    const std::size_t depth=path.size();
    const int start=resuming && depth<restart.size()?restart[depth]:0;
    if(start<0 || (resuming && depth<restart.size() && start>=static_cast<int>(moves.size()))) {
      std::cerr<<"Invalid restart prefix at depth "<<depth<<"\n"; std::exit(2);
    }
    const int end=depth<fixedPrefix.size() ? fixedPrefix[depth]+1 : static_cast<int>(moves.size());
    for(int i=start;i<end;++i) {
      const Move m=moves[i];
      const Mask remaining=left & ~(Mask{1}<<(m.k-1));
      if(empty) b.firstCorner=m.k;
      std::fill_n(b.height.begin()+gap.x,m.width,gap.y+m.height);
      placed.push_back({gap.board,m.k,gap.x,gap.y,m.width,m.height});
      path.push_back(i);
      dfs(remaining,resuming && depth<restart.size() && i==start);
      if(found) return;
      placed.pop_back();path.pop_back();
      std::fill_n(b.height.begin()+gap.x,m.width,gap.y);
      if(empty) b.firstCorner=0;
      if(stopped) return;
    }
  }
};

#include <cmath>
struct Driver {
 int bound;std::uint64_t budget;
 std::array<int,176*176+1> root{};
 std::array<std::uint64_t,13> count{},square{},fit{},positive{},partial{};
 std::uint64_t visits=0;
 Driver(int b,std::uint64_t cap):bound(b),budget(cap){for(int i=2;i<=176;i+=2)root[i*i]=i;}
 void subsets(Mask left,int n,Mask acc,int area,int largest){
   if(n){
     ++count[n];int s=root[area];if(s)++square[n];
     if(s>largest+1){
       ++fit[n];Search test({s},budget,0);test.dfs(acc,false);visits+=test.nodes;
       if(test.found){++positive[n];std::cout<<"witness "<<std::hex<<acc<<std::dec<<" "<<s<<"\n";}
       if(test.stopped){++partial[n];std::cout<<"partial "<<std::hex<<acc<<std::dec<<" "<<s<<"\n";}
     }
   }
   if(n<bound)while(left){
     Mask bit=left&-left;left^=bit;int k=std::countr_zero(bit)+1;subsets(left,n+1,acc|bit,area+k*(k+1),k);
   }
 }
};
int main(int argc,char**argv){
 if(argc!=4)return 2;
 Mask m=std::stoull(argv[1],nullptr,16);Driver d(std::stoi(argv[2]),std::stoull(argv[3]));d.subsets(m,0,0,0,0);
 std::cout<<"visits="<<d.visits<<"\n";for(int i=1;i<=d.bound;++i)std::cout<<"class "<<i<<" "<<d.count[i]<<" "<<d.square[i]<<" "<<d.fit[i]<<" "<<d.positive[i]<<" "<<d.partial[i]<<"\n";
}
