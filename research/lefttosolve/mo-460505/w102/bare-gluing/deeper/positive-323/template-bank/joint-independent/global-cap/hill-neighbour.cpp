// Exhaustive endpoint-transversal search in a fixed 56-cap projection.
// Usage: hill-neighbour TABLE DELTA FIRST LAST  (zero-based root indices, half-open).
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
constexpr int cap_size = 56, exterior_size = 308, matchings = 10, roots = 36;
using Edge = std::array<int,2>;
struct Root { int point, bits, size; };
struct Work {
  int target;
  std::array<int,cap_size> cap;
  std::array<int,exterior_size> points;
  std::array<std::array<Edge,matchings>,exterior_size> pairs;
  std::array<Root,roots> reps;
  std::array<std::array<std::array<unsigned short,256>,7>,exterior_size> lookup{};
  std::uint64_t checks=0, secondary=0;
  std::map<Mask,std::vector<int>> solutions;

  Work(std::istream &in,int delta) : target(delta) {
    for(auto &x:cap)in>>x;
    for(int i=0;i<exterior_size;i++){
      in>>points[i];std::array<unsigned short,cap_size> incoming{};
      for(int j=0;j<matchings;j++)for(auto &x:pairs[i][j]){in>>x;if(x<0||x>=cap_size||incoming[x])throw std::runtime_error("invalid matching");incoming[x]=1u<<j;}
      for(int k=0;k<7;k++)for(int b=1;b<256;b++){
        const auto bit=std::countr_zero(static_cast<unsigned>(b));lookup[i][k][b]=lookup[i][k][b&(b-1)]|incoming[8*k+bit];
      }
    }
    int full=0;for(auto &r:reps){in>>r.point>>r.bits>>r.size;full+=r.size;}
    if(!in||full!=315392)throw std::runtime_error("invalid input");
  }
  unsigned hit(int i,Mask w)const{
    const auto &l=lookup[i];
    return l[0][w&255]|l[1][w>>8&255]|l[2][w>>16&255]|l[3][w>>24&255]|l[4][w>>32&255]|l[5][w>>40&255]|l[6][w>>48&255];
  }
  void check(Mask w,const unsigned short *can,int n,int budget,int from){
    ++checks;
    std::array<unsigned short,exterior_size> next,unhit;
    int available=0,complete=0;
    for(int j=0;j<n;j++){
      const int id=can[j];const unsigned missing=1023u^hit(id,w);
      if(std::popcount(missing)<=budget){
        next[available]=id;unhit[available]=missing;++available;if(!missing)++complete;
      }
      if(available+n-j-1<target)return;
    }
    if(complete>=target){
      if(!solutions.count(w)){auto &s=solutions[w];for(int v=0;v<exterior_size;v++)if(hit(v,w)==1023u)s.push_back(points[v]);}
      return;
    }
    if(!budget)return;
    Mask choices=0;
    for(int j=0;j<available;j++)for(unsigned m=unhit[j];m;m&=m-1){
      const auto &p=pairs[next[j]][std::countr_zero(m)];choices|=(Mask{1}<<p[0])|(Mask{1}<<p[1]);
    }
    choices&=~w;choices&=(~Mask{0})<<from;
    for(;choices;choices&=choices-1){int x=std::countr_zero(choices);check(w|(Mask{1}<<x),next.data(),available,budget-1,x+1);}
  }
  void choose(const Edge *edges,int rem,Mask w,const unsigned short *prefix,int n,int budget){
    if(!rem){++secondary;check(w,prefix,n,budget,0);return;}
    for(int x:edges[rem-1])choose(edges,rem-1,w|(Mask{1}<<x),prefix,n,budget);
  }
  void search(int root){
    checks=0;secondary=0;solutions.clear();
    const Root item=reps[root];const auto row=std::find(points.begin(),points.end(),item.point)-points.begin();if(row==exterior_size)throw std::runtime_error("unknown point");
    Mask w=0;for(int j=0;j<matchings;j++)w|=Mask{1}<<pairs[row][j][(item.bits>>j)&1];
    std::vector<std::pair<int,int>> eligible;
    for(int i=0;i<exterior_size;i++){const int d=10-std::popcount(hit(i,w));if(d<=target-10)eligible.emplace_back(d,i);}
    std::sort(eligible.begin(),eligible.end());
    std::array<unsigned short,exterior_size> prefix;
    for(int k=0;k<static_cast<int>(eligible.size());k++){
      const auto [d,i]=eligible[k];prefix[k]=i;
      if(k+1<target)continue;
      unsigned absent=1023u^hit(i,w);std::array<Edge,10> edges;int todo=0;
      for(;absent;absent&=absent-1)edges[todo++]=pairs[i][std::countr_zero(absent)];
      choose(edges.data(),todo,w,prefix.data(),k+1,target-10-d);
    }
    std::cout<<"{\"root\":"<<root<<",\"point\":"<<item.point<<",\"transversal\":"<<item.bits<<",\"delta\":"<<target
             <<",\"secondary\":"<<secondary<<",\"checks\":"<<checks<<",\"solutions\":[";
    bool first=true;for(const auto &[holes,good]:solutions){if(!first)std::cout<<',';first=false;std::cout<<"{\"holes\":[";bool a=true;
      for(int i=0;i<cap_size;i++)if((holes>>i)&1){if(!a)std::cout<<',';std::cout<<cap[i];a=false;}
      std::cout<<"],\"accessible\":[";for(size_t i=0;i<good.size();i++){if(i)std::cout<<',';std::cout<<good[i];}std::cout<<"]}";}
    std::cout<<"]}"<<std::endl;
  }
};
int main(int argc,char **argv){
  if(argc!=5)return 2;
  std::ifstream in(argv[1]);const int delta=std::stoi(argv[2]),first=std::stoi(argv[3]),last=std::stoi(argv[4]);
  if(delta<10||delta>56||first<0||last>roots||last<=first)return 2;
  Work w(in,delta);for(int i=first;i<last;i++)w.search(i);
}
