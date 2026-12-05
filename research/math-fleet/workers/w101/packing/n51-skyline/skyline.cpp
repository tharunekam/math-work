#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <sstream>
#include <string>
#include <vector>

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
struct Search {
  std::vector<Board> boards;
  std::vector<Placement> placed;
  std::vector<int> path, restart, next;
  std::uint64_t nodes = 0, budget;
  int first;
  bool found = false, stopped = false;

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
    if (!left) {
      for (const auto &b:boards)
        for(int x=0;x<b.side;++x) if(b.height[x]!=b.side) return;
      found=true; return;
    }
    const auto sums=shortSums(left);
    Gap gap;
    if(!chooseGap(sums,gap) || gap.board<0) return;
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
    for(int i=start;i<static_cast<int>(moves.size());++i) {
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

int main(int argc,char **argv) {
  if(argc<4) { std::cerr<<"usage: skyline fixture|n51 first-corner budget [resume]\n";return 2; }
  const bool fixture=std::string(argv[1])=="fixture";
  if(!fixture && std::string(argv[1])!="n51") return 2;
  const int first=std::stoi(argv[2]);
  Search s(fixture?std::vector<int>{16}:std::vector<int>{126,176},std::stoull(argv[3]),first);
  Mask mask=fixture?0:(Mask{1}<<51)-1;
  if(fixture) for(int k:{2,3,4,5,6,7,9}) mask|=Mask{1}<<(k-1);
  if(argc==5 && argv[4][0]) {
    std::istringstream in(argv[4]);std::string token;
    while(std::getline(in,token,',')) s.restart.push_back(std::stoi(token));
  }
  s.dfs(mask,!s.restart.empty());
  std::cout<<"nodes="<<s.nodes<<"\nstatus="<<(s.found?"witness":s.stopped?"partial":"exhausted")<<"\n";
  if(s.stopped) {
    std::cout<<"resume=";
    for(std::size_t j=0;j<s.next.size();++j) std::cout<<(j?",":"")<<s.next[j];
    std::cout<<"\n";
  }
  if(s.found) for(const auto &p:s.placed)
    std::cout<<"tile "<<p.board<<" "<<p.k<<" "<<p.x<<" "<<p.y<<" "<<p.width<<" "<<p.height<<"\n";
}
