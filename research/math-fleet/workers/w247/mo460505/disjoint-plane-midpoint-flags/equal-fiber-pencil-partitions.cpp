#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using Mask=std::uint64_t;
using Block=std::array<int,6>;
constexpr Mask full=(Mask(1)<<60)-1;
struct Group {unsigned rows;Mask points;};
struct Census {
  int b;
  std::array<std::vector<Group>,6> groups;
  std::array<long long,7> accepted{};
  Census(const std::vector<Block>& design,const Block& anchor,int multiplicity):b(multiplicity){
    std::array<int,66> position{};position.fill(-1);
    int next=0;
    for(int x=0;x<66;x++)
      if(std::find(anchor.begin(),anchor.end(),x)==anchor.end())position[x]=next++;
    assert(next==60);
    for(int axis=0;axis<6;axis++){
      std::vector<Mask> rows;
      Mask cover=0;
      for(const Block& block:design){
        if(block==anchor||std::find(block.begin(),block.end(),anchor[axis])==block.end())continue;
        Mask part=0;
        for(int x:block)if(position[x]>=0)part|=Mask(1)<<position[x];
        assert(std::popcount(part)==5 && !(cover&part));
        cover|=part;rows.push_back(part);
      }
      assert(rows.size()==12&&cover==full);
      for(unsigned set=0;set<4096;set++){
        if(std::popcount(set)!=b)continue;
        Mask support=0;
        for(int i=0;i<12;i++)if((set>>i)&1)support|=rows[i];
        groups[axis].push_back({set,support});
      }
    }
  }
  void visitAxis(int axis,const std::vector<Mask>& atoms){
    accepted[axis]++;
    if(axis==6)return;
    std::array<std::vector<const Group*>,12> byRow;
    for(const auto& group:groups[axis]){
      bool valid=true;
      for(Mask atom:atoms)if(std::popcount(atom&group.points)%b){valid=false;break;}
      if(valid)for(int j=0;j<12;j++)if((group.rows>>j)&1)byRow[j].push_back(&group);
    }
    for(const auto& list:byRow)if(list.empty())return;
    std::array<Mask,6> chosen{};
    auto partition=[&](auto&& self,unsigned used,int n)->void{
      if(used==4095){
        std::vector<Mask> refined;
        for(int j=0;j<n;j++)for(Mask atom:atoms){
          Mask cell=chosen[j]&atom;
          if(cell)refined.push_back(cell);
        }
        visitAxis(axis+1,refined);
        return;
      }
      int first=std::countr_zero((~used)&4095u);
      for(const Group* group:byRow[first]){
        if(used&group->rows)continue;
        chosen[n]=group->points;
        self(self,used|group->rows,n+1);
      }
    };
    partition(partition,0,0);
  }
};
int main(int argc,char** argv){
  assert(argc==2);
  int b=std::stoi(argv[1]);assert(b==2||b==3||b==4||b==6);
  {
    Block anchor{0,1,2,3,4,5};std::vector<Block> design{anchor};
    const int fibers=60/b;
    for(int axis=0;axis<6;axis++)for(int t=0;t<12/b;t++)for(int row=0;row<b;row++){
      Block part{};part[0]=axis;
      for(int j=0;j<5;j++){
        int fiber=(5*t+j+axis)%fibers;
        part[j+1]=6+b*fiber+(row+j*axis)%b;
      }
      design.push_back(part);
    }
    Census positive(design,anchor,b);
    for(auto& candidates:positive.groups){
      std::erase_if(candidates,[&](const Group& g){
        for(int i=0;i<12;i+=b)if(g.rows==(((1u<<b)-1)<<i))return false;
        return true;
      });
    }
    positive.visitAxis(0,{full});
    assert(positive.accepted[6]==1);
  }
  std::string name;int n;
  while(std::cin>>name>>n){
    std::vector<Block> design(143);
    for(auto& row:design)for(int& x:row)std::cin>>x;
    for(int k=0;k<n;k++){
      int index,orbit;std::cin>>index>>orbit;
      Census work(design,design[index],b);work.visitAxis(0,{full});
      std::cout<<name<<" "<<index<<" "<<orbit;
      for(long long a:work.accepted)std::cout<<" "<<a;
      std::cout<<std::endl;
    }
  }
}
