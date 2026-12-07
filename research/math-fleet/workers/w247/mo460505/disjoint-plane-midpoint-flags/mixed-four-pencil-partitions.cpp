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
  std::array<std::vector<Group>,6> groups;
  std::array<long long,7> accepted{};
  Census(const std::vector<Block>& design,const Block& anchor){
    std::array<int,66> position{};position.fill(-1);int n=0;
    for(int x=0;x<66;x++)
      if(std::find(anchor.begin(),anchor.end(),x)==anchor.end())position[x]=n++;
    assert(n==60);
    for(int axis=0;axis<6;axis++){
      std::vector<Mask> rows;Mask cover=0;
      for(const auto& block:design){
        if(block==anchor||std::find(block.begin(),block.end(),anchor[axis])==block.end())continue;
        Mask row=0;
        for(int x:block)if(position[x]>=0)row|=Mask(1)<<position[x];
        assert(std::popcount(row)==5&&!(cover&row));cover|=row;rows.push_back(row);
      }
      assert(rows.size()==12 && cover==full);
      for(unsigned set=0;set<4096;set++){
        int size=std::popcount(set);if(size!=2 && size!=4)continue;
        Mask points=0;
        for(int j=0;j<12;j++)if((set>>j)&1)points|=rows[j];
        groups[axis].push_back({set,points});
      }
    }
  }
  void axis(int i,const std::vector<Mask>& ordinary,Mask m0,Mask m1){
    accepted[i]++;
    if(i==6)return;
    std::vector<const Group*> small0,small1,large;
    std::array<const Group*,4096> largeMask{};
    for(const auto& g:groups[i]){
      bool small=std::popcount(g.rows)==2;
      int a=std::popcount(g.points&m0)%4,b=std::popcount(g.points&m1)%4;
      if(i && ((!small && (a||b)) || (small && !((a==2 && b==0)||(a==0 && b==2)))))continue;
      bool legal=true;
      for(Mask part:ordinary)if(std::popcount(g.points&part)%4){legal=false;break;}
      if(!legal)continue;
      if(small){
        if(!i||a==2)small0.push_back(&g);
        if(!i||b==2)small1.push_back(&g);
      }else{large.push_back(&g);largeMask[g.rows]=&g;}
    }
    for(const Group* s:small0)for(const Group* t:small1){
      if((s->rows&t->rows)||(!i && s->rows>=t->rows))continue;
      unsigned smallRows=s->rows|t->rows;
      for(const Group* u:large){
        if(smallRows&u->rows)continue;
        unsigned other=4095u^(smallRows|u->rows);
        if(u->rows>=other||!largeMask[other])continue;
        const Group* v=largeMask[other];
        if(!i){axis(1,{u->points,v->points},s->points,t->points);continue;}
        std::vector<Mask> ref;Mask next0=s->points&m0,next1=t->points&m1;
        assert(std::popcount(next0)%4==2 && std::popcount(next1)%4==2);
        for(const Group* g:{s,t,u,v}){
          for(Mask part:ordinary)if(g->points&part)ref.push_back(g->points&part);
          if(g!=s && (g->points&m0))ref.push_back(g->points&m0);
          if(g!=t && (g->points&m1))ref.push_back(g->points&m1);
        }
        axis(i+1,ref,next0,next1);
      }
    }
  }
};
int main(){
  {
    Block anchor{0,1,2,3,4,5};std::vector<Block> design{anchor};
    for(int axis=0;axis<6;axis++){
      std::array<std::vector<int>,4> rows;
      for(int j=0;j<4;j++)rows[j/2].push_back(j+6);
      for(int j=0;j<14;j++){
        int group=j<4?j/2:2+(j-4)/5;
        for(int v=0;v<4;v++)rows[group].push_back(10+4*((j+axis)%14)+v);
      }
      for(const auto& part:rows)for(size_t n=0;n<part.size();n+=5){
        Block b{};b[0]=axis;std::copy_n(part.begin()+n,5,b.begin()+1);design.push_back(b);
      }
    }
    Census positive(design,anchor);
    for(auto& list:positive.groups)std::erase_if(list,[](const Group& g){
      return g.rows!=3&&g.rows!=12&&g.rows!=240&&g.rows!=3840;
    });
    positive.axis(0,{},0,0);assert(positive.accepted[6]==1);
  }
  std::string name;int n;
  while(std::cin>>name>>n){
    std::vector<Block> design(143);
    for(auto& b:design)for(int& x:b)std::cin>>x;
    for(int k=0;k<n;k++){
      int idx,orbit;std::cin>>idx>>orbit;
      Census s(design,design[idx]);s.axis(0,{},0,0);
      std::cout<<name<<" "<<idx<<" "<<orbit;
      for(long long h:s.accepted)std::cout<<" "<<h;
      std::cout<<std::endl;
    }
  }
}
