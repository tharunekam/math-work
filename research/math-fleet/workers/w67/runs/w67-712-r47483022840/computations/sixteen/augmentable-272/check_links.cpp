#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <vector>
using M=unsigned;constexpr int N=15;constexpr M full=(1u<<N)-1;
using Rows=std::array<M,N>;
struct Cover{
 Rows conflicts{};std::array<M,6> blocks{};std::uint64_t nodes=0;
 bool color(M remaining){
  ++nodes;if(!remaining)return true;
  int v=-1,best=-1;
  for(M p=remaining;p;p&=p-1){
   int i=std::countr_zero(p),sat=0;
   for(auto b:blocks)sat+=bool(b&conflicts[i]);
   int score=32*sat+std::popcount(conflicts[i]&remaining);
   if(score>best){best=score;v=i;}
  }
  for(auto& b:blocks){
   if(b&conflicts[v])continue;
   bool fresh=b==0;
   b|=1u<<v;if(color(remaining^(1u<<v)))return true;
   b^=1u<<v;if(fresh)break;
  }
  return false;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;std::ifstream in(argv[1]);std::ofstream cert(argv[2]);
 std::array<std::vector<M>,N> seven;
 for(M s=0;s<=full;s++)if(std::popcount(s)==7)for(int i=0;i<N;i++)if(!(s>>i&1))seven[i].push_back(s);
 std::string w;int nr=0;uint64_t comparisons=0,covers=0,exceptions=0,nodes=0;
 while(std::getline(in,w)){
  std::array<Rows,N> H{};int bit=0,edges=0;
  for(int i=0;i<N;i++)for(int j=i+1;j<N;j++)for(int k=j+1;k<N;k++){
   if(w.at(bit++)=='0')continue;++edges;
   H[i][j]|=1u<<k;H[i][k]|=1u<<j;H[j][i]|=1u<<k;H[j][k]|=1u<<i;H[k][i]|=1u<<j;H[k][j]|=1u<<i;
  }
  if(edges!=273||bit!=int(w.size()))throw std::runtime_error("ordinary word");
  for(int i=0;i<N;i++){
   for(M s:seven[i]){
    ++comparisons;bool hit=false;
    for(M t=s;t;t&=t-1){
     int j=std::countr_zero(t);if(H[i][j]&s){hit=true;break;}
    }
    if(!hit)throw std::runtime_error("seven independent link vertices");
   }
   Cover c;for(int j=0;j<N;j++)c.conflicts[j]=full&~((1u<<i)|(1u<<j)|H[i][j]);
   bool ok=c.color(full^(1u<<i));nodes+=c.nodes;
   if(ok){
    M joined=0;for(auto b:c.blocks){
     if(joined&b)throw std::runtime_error("overlap");joined|=b;
     for(M t=b;t;t&=t-1)if(c.conflicts[std::countr_zero(t)]&b)throw std::runtime_error("bad clique");
    }
    if(joined!=(full^(1u<<i)))throw std::runtime_error("not a cover");++covers;
    for(M b:c.blocks){unsigned char lo=b&255,hi=b>>8;cert.put(lo);cert.put(hi);}
   }else{
    for(int k=0;k<12;k++)cert.put(0);++exceptions;
   }
  }
  ++nr;
 }
 std::cout<<"{\"ordinary_types\":"<<nr<<",\"vertex_links\":"<<nr*N<<",\"seven_subsets\":"<<comparisons
  <<",\"six_clique_covers\":"<<covers<<",\"uncovered_by_six_cliques\":"<<exceptions<<",\"color_nodes\":"<<nodes<<"}\n";
}
