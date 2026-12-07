#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <string>
#include <vector>
using Mask=std::uint64_t;
using Block=std::array<int,6>;
constexpr Mask universe=(Mask(1)<<60)-1;
struct ColoredPencil {
  std::array<std::array<int,60>,60> relation{};
  std::array<std::array<Mask,7>,60> neighbors{};
  std::array<int,60> image{};
  long long nodes=0,automorphisms=0;
  std::map<int,int> involutions;
  ColoredPencil() {
    for(auto& row:relation)row.fill(6);
    for(int x=0;x<60;x++)relation[x][(x+1)%60]=relation[(x+1)%60][x]=0;
    buildNeighbors();
  }
  ColoredPencil(const std::vector<Block>& design, const Block& anchor){
    std::array<int,66> pos{};pos.fill(-1);
    int n=0;
    for(int x=0;x<66;x++)if(std::find(anchor.begin(),anchor.end(),x)==anchor.end())pos[x]=n++;
    assert(n==60);
    for(auto& row:relation)row.fill(6);
    for(int coord=0;coord<6;coord++){
      Mask cover=0;
      for(const auto& b:design){
        if(b==anchor||std::find(b.begin(),b.end(),anchor[coord])==b.end())continue;
        Mask row=0;
        for(int v:b)if(pos[v]>=0)row|=Mask(1)<<pos[v];
        assert(std::popcount(row)==5 && !(cover&row));
        cover|=row;
        for(int x:b)for(int y:b)if(x!=y&&pos[x]>=0&&pos[y]>=0){
          assert(relation[pos[x]][pos[y]]==6);relation[pos[x]][pos[y]]=coord;
        }
      }
      assert(cover==universe);
    }
    buildNeighbors();
  }
  void buildNeighbors(){
    for(int x=0;x<60;x++)for(int y=0;y<60;y++)
      if(x!=y)neighbors[x][relation[x][y]]|=Mask(1)<<y;
  }
  void extend(Mask remaining,const std::array<Mask,60>& possible){
    nodes++;
    if(!remaining){
      automorphisms++;
      int fixed=0;
      for(int x=0;x<60;x++){
        if(image[image[x]]!=x)return;
        fixed+=(image[x]==x);
      }
      if(fixed<60)involutions[fixed]++;
      return;
    }
    int x=-1,m=61;
    for(Mask todo=remaining;todo;todo&=todo-1){
      int a=std::countr_zero(todo),k=std::popcount(possible[a]);
      if(!k)return;
      if(k<m){m=k;x=a;}
    }
    Mask rest=remaining^(Mask(1)<<x);
    for(Mask choices=possible[x];choices;choices&=choices-1){
      int y=std::countr_zero(choices);
      auto next=possible;
      for(Mask todo=rest;todo;todo&=todo-1){
        int a=std::countr_zero(todo);
        next[a]&=neighbors[y][relation[x][a]];
      }
      image[x]=y;extend(rest,next);
    }
  }
  void run(){
    std::array<Mask,60> possible{};possible.fill(universe);
    extend(universe,possible);assert(automorphisms>=1);
  }
};
int main(){
  ColoredPencil cycle;cycle.run();
  assert(cycle.automorphisms==120);
  assert((cycle.involutions==std::map<int,int>{{0,31},{2,30}}));
  std::string name;int n;
  while(std::cin>>name>>n){
    std::vector<Block> design(143);
    for(auto& b:design)for(int& x:b)std::cin>>x;
    for(int k=0;k<n;k++){
      int idx,orbit;std::cin>>idx>>orbit;
      ColoredPencil test(design,design[idx]);test.run();
      std::cout<<name<<" "<<idx<<" "<<orbit<<" "<<test.nodes<<" "<<test.automorphisms;
      for(const auto& [fixed,count]:test.involutions)std::cout<<" "<<fixed<<":"<<count;
      std::cout<<std::endl;
    }
  }
}
