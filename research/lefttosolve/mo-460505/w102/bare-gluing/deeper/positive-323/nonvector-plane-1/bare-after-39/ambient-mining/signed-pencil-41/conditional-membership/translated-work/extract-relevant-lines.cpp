// Extract the positive and negative paths actually used by a translated-plane terminal.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>
namespace {
constexpr int N=2187, cell_count=3481*N;
using Edge=std::array<std::uint16_t,6>;
template<class T>std::vector<T> read(const std::string&name){
 std::ifstream in(name,std::ios::binary|std::ios::ate);
 if(!in)throw std::runtime_error("missing "+name);
 auto size=in.tellg();if(size<0||size%sizeof(T))throw std::runtime_error("invalid length");
 std::vector<T>b(size/sizeof(T));in.seekg(0);in.read(reinterpret_cast<char*>(b.data()),size);
 if(!in)throw std::runtime_error("truncated "+name);return b;
}
struct Vertex{int key=0;std::vector<std::pair<int,int>>adj;};
}
int main(int argc,char**argv){
 if(argc!=2)throw std::runtime_error("one signed total required");
 std::string t=argv[1];
 auto ids=read<std::uint32_t>("export.groups");auto flags=read<std::uint8_t>("physical-6118.bin");
 if(ids.size()!=cell_count||flags.size()!=cell_count)throw std::runtime_error("wrong archive lengths");
 std::vector<std::uint8_t>base(cell_count);
 for(int i=0;i<cell_count;++i)base[ids[i]]|=flags[i];
 auto edges=read<Edge>("trace-"+t+".bin");
 std::unordered_map<int,int> index;std::vector<Vertex> nodes;
 auto node=[&](int key){
  auto [it,inserted]=index.emplace(key,nodes.size());
  if(inserted)nodes.push_back(Vertex{key,{}});return it->second;
 };
 std::vector<int> anchor;anchor.reserve(edges.size());
 for(int i=0;i<(int)edges.size();++i){
  auto [f,x,y,z,d,s]=edges[i];int a=node(ids[f*N+x]),u=node(ids[f*N+y]),v=node(ids[f*N+z]);
  anchor.push_back(a);nodes[u].adj.emplace_back(v,i);nodes[v].adj.emplace_back(u,i);
 }
 std::ifstream input("claims-"+t+".txt");int raw,flag;
 std::vector<std::pair<int,int>> claims;
 while(input>>raw>>flag){if(raw<0||raw>=cell_count||(flag!=1&&flag!=2))throw std::runtime_error("terminal claim");
  claims.emplace_back(node(ids[raw]),flag);}
 if(claims.empty())throw std::runtime_error("empty terminal");
 std::vector<int>visit(nodes.size()),back(nodes.size()),via(nodes.size()),pending;
 int stamp=0;
 auto paths=[&](int start,int polarity,int cutoff){
  ++stamp;std::vector<int> queue{start};visit[start]=stamp;std::size_t i=0;
  for(;i<queue.size();++i){
   int u=queue[i];if(base[nodes[u].key]==polarity){
    while(u!=start){pending.push_back(via[u]);u=back[u];}return;
   }
   for(auto [v,edge]:nodes[u].adj)if(edge<cutoff&&visit[v]!=stamp){
    visit[v]=stamp;back[v]=u;via[v]=edge;queue.push_back(v);
   }
  }
  throw std::runtime_error("no chronological witness for reported incidence");
 };
 for(auto [v,k]:claims)paths(v,k,edges.size());
 std::vector<bool> used(edges.size());
 while(!pending.empty()){
  int e=pending.back();pending.pop_back();if(used[e])continue;
  used[e]=true;paths(anchor[e],1,e);
 }
 std::ofstream out("selected-"+t+".txt");for(int i=0;i<(int)used.size();++i)if(used[i])out<<i<<'\n';
 if(!out)throw std::runtime_error("output failed");
}
