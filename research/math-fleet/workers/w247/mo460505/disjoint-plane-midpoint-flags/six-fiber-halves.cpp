#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Block = std::array<int,6>;
using CandidateSet = std::array<Mask,8>;
constexpr Mask exterior = (Mask(1)<<60)-1;

struct HalfSearch {
  std::array<std::vector<Mask>,6> halves;
  std::array<std::array<std::vector<CandidateSet>,6>,6> compatible;
  std::array<long long,7> passed{};

  HalfSearch(const std::vector<Block>& blocks, const Block& anchor) {
    std::array<int,66> coordinate{};
    coordinate.fill(-1);
    int count=0;
    for(int point=0;point<66;point++)
      if(std::find(anchor.begin(),anchor.end(),point)==anchor.end()) coordinate[point]=count++;
    assert(count==60);
    for(int axis=0;axis<6;axis++){
      std::vector<Mask> parts;
      Mask covered=0;
      for(const auto& b:blocks){
        if(b==anchor||std::find(b.begin(),b.end(),anchor[axis])==b.end())continue;
        Mask part=0;
        for(const int x:b)if(coordinate[x]>=0)part|=Mask(1)<<coordinate[x];
        assert(std::popcount(part)==5 && !(covered&part));
        parts.push_back(part);covered|=part;
      }
      assert(parts.size()==12 && covered==exterior);
      for(unsigned choice=1;choice<(1u<<12);choice+=2){
        if(std::popcount(choice)!=6)continue;
        Mask half=0;
        for(int t=0;t<12;t++)if(choice>>t&1)half|=parts[t];
        halves[axis].push_back(half);
      }
      assert(halves[axis].size()==462);
    }
    for(int i=0;i<6;i++)for(int j=i+1;j<6;j++){
      compatible[i][j].resize(462);
      for(int a=0;a<462;a++)for(int b=0;b<462;b++)
        if(std::popcount(halves[i][a]&halves[j][b])%6==0)
          compatible[i][j][a][b/64]|=Mask(1)<<(b%64);
    }
  }

  void search(int axis,const std::array<CandidateSet,6>& allowed,
              const std::array<Mask,10>& atoms,int size){
    passed[axis]++;
    if(axis==6)return;
    for(int word=0;word<8;word++){
      Mask flags=allowed[axis][word];
      while(flags){
        const int pos=64*word+std::countr_zero(flags);
        flags&=flags-1;
        const Mask half=halves[axis][pos];
        std::array<Mask,10> refined{};
        int n=0;bool valid=true;
        for(int t=0;t<size;t++){
          const Mask a=half&atoms[t],b=atoms[t]^a;
          if(std::popcount(a)%6){valid=false;break;}
          if(a)refined[n++]=a;
          if(b)refined[n++]=b;
        }
        if(!valid)continue;
        auto next=allowed;
        for(int j=axis+1;j<6;j++)
          for(int w=0;w<8;w++)next[j][w]&=compatible[axis][j][pos][w];
        search(axis+1,next,refined,n);
      }
    }
  }

  void run(){
    std::array<CandidateSet,6> allowed{};
    for(auto& a:allowed){
      a.fill(~Mask(0));a[7]=(Mask(1)<<(462-448))-1;
    }
    std::array<Mask,10> atoms{};atoms[0]=exterior;
    search(0,allowed,atoms,1);
  }
};

int main(){
  // A synthetic ten-by-six fiber system validates the complete positive path
  // through the same six successive atom-refinement steps.
  {
    Block anchor{0,1,2,3,4,5};
    std::vector<Block> sample{anchor};
    std::array<Mask,6> truth{};
    for(int axis=0;axis<6;axis++)for(int side=0;side<2;side++)for(int row=0;row<6;row++){
      Block b{};b[0]=axis;
      for(int j=0;j<5;j++){
        const int fiber=(axis+5*side+j)%10;
        b[j+1]=6+6*fiber+(row+(j+1)*axis)%6;
        if(side==0)truth[axis]|=Mask(1)<<(b[j+1]-6);
      }
      sample.push_back(b);
    }
    HalfSearch control(sample,anchor);
    std::array<CandidateSet,6> chosen{};
    for(int i=0;i<6;i++){
      auto it=std::find(control.halves[i].begin(),control.halves[i].end(),truth[i]);
      assert(it!=control.halves[i].end());
      int idx=int(it-control.halves[i].begin());
      chosen[i][idx/64]=Mask(1)<<(idx%64);
    }
    std::array<Mask,10> atoms{};atoms[0]=exterior;
    control.search(0,chosen,atoms,1);
    assert(control.passed[6]==1);
  }
  std::string name;int orbitCount;
  while(std::cin>>name>>orbitCount){
    std::vector<Block> blocks(143);
    for(auto& b:blocks)for(int& x:b)std::cin>>x;
    for(int k=0;k<orbitCount;k++){
      int anchor,orbit;std::cin>>anchor>>orbit;
      HalfSearch solver(blocks,blocks[anchor]);solver.run();
      std::cout<<name<<" "<<anchor<<" "<<orbit;
      for(const auto n:solver.passed)std::cout<<" "<<n;
      std::cout<<std::endl;
    }
  }
}
