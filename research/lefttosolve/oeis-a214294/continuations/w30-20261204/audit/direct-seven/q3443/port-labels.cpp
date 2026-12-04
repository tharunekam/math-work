#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <unordered_map>
#include <vector>
using U=std::uint32_t;using K=std::uint64_t;
constexpr U F=(1u<<16)-1, BASE=1u<<18, EDGE=BASE-1;
struct Profile { unsigned id; std::array<U,16> columns; };
struct Travel {
 std::array<std::vector<std::array<U,3>>,65536> groups; std::unordered_map<U,std::vector<std::array<U,3>>> byLast;
 Travel(){
  std::vector<K> src{0};
  for(unsigned r=0;r<16;r++)for(unsigned a:{0u,2u})for(unsigned b:{0u,2u}){
   K t=0;for(unsigned i=0;i<3;i++)for(unsigned j=0;j<3;j++)if(i==a||j==b)t|=K(1)<<(j*18+r+i);
   auto lim=src.size();for(size_t i=0;i<lim;i++)if(!(src[i]&t))src.push_back(src[i]|t);
  }
  std::sort(src.begin(),src.end());src.erase(std::unique(src.begin(),src.end()),src.end());assert(src.size()==307573);
  for(K x:src){std::array<U,3> g={U(x&EDGE),U((x>>18)&EDGE),U(x>>36)};groups[x&F].push_back(g);byLast[g[2]].push_back(g);}
 }
 void step(const std::vector<K>& before,U target,std::vector<K>& next){
  next.clear();
  for(K v:before){
   U u=v&EDGE,w=v>>18;if((u&F)&~target)continue;
   for(auto g:groups[target&~u]){
    if(!(u&g[0])&&!(w&g[1]))next.push_back(K(w|g[1])|(K(g[2])<<18));
   }
  }
  std::sort(next.begin(),next.end());next.erase(std::unique(next.begin(),next.end()),next.end());
 }
 template<class Callback> void all(std::vector<Profile>& profiles,unsigned width,Callback fn){
  std::sort(profiles.begin(),profiles.end(),[](auto& a,auto& b){return a.columns<b.columns;});
  std::array<std::vector<K>,17> history;history[0]={0};std::array<U,16> last{};bool first=true;K steps=0,term=0,peak=0;
  for(unsigned ix=0;ix<profiles.size();ix++){
   auto &p=profiles[ix];unsigned shared=0;
   if(!first)while(shared<width&&last[shared]==p.columns[shared])shared++;
   for(unsigned j=shared;j<width;j++){step(history[j],p.columns[j],history[j+1]);steps++;peak=std::max(K(history[j+1].size()),peak);}
   term+=history[width].size();fn(p,history);last=p.columns;first=false;
   if((ix+1)%5000==0)std::cerr<<"PHASE "<<width<<" "<<ix+1<<" / "<<profiles.size()<<" steps "<<steps<<"\n";
  }
  std::cerr<<"DONE "<<width<<" "<<profiles.size()<<" steps "<<steps<<" terminal "<<term<<" peak "<<peak<<"\n";
 }
};
std::vector<Profile> read(unsigned n,unsigned h){
 std::vector<Profile> out;for(unsigned i=0;i<n;i++){Profile p{};p.id=i;p.columns.fill(F);for(unsigned j=0;j<h;j++){
 unsigned v;std::cin>>v;assert(v<256);p.columns[v%16]&=~(1u<<(v/16));}out.push_back(p);}return out;
}
K key(U a,U b,unsigned x){return ((K(a)<<16)|b)<<4|x;}
unsigned protrude(U a,U b){return (a>>16)|((b>>16)<<2);}

#include <fstream>
#include <unordered_set>
#include <tuple>
struct Match { uint16_t lid,rid; K ls,rs; };
struct Edge {K from,to;unsigned bits;auto operator<=>(const Edge&) const=default;};
void write32(std::ofstream& out,U x){out.write((char*)&x,4);}
void write64(std::ofstream& out,K x){out.write((char*)&x,8);}
void cornerProjections(Travel& t,std::vector<Profile> candidates,unsigned w,const std::vector<std::unordered_set<K>>& ends,const char* path){
 candidates.erase(std::remove_if(candidates.begin(),candidates.end(),[&](const Profile& p){return ends[p.id].empty();}),candidates.end());
 K total=0,peak=0,edges=0;std::unordered_set<U> all;std::ofstream out(path,std::ios::binary);
 t.all(candidates,w,[&](const Profile& p,const auto& history){
  std::array<std::vector<Edge>,16> graph;
  std::unordered_set<K> next=ends[p.id];
  for(int col=int(w)-1;col>=0;--col){
   std::unordered_set<K> prev;U target=p.columns[col];
   for(K n:next){U v=n&EDGE,z=n>>18;
    auto ng=t.byLast.find(z);if(ng==t.byLast.end())continue;
    for(auto g:ng->second){
     if((g[1]&~v)||((g[0]&F)&~target))continue;
     U required=target^(g[0]&F),free=3^(g[0]>>16),prior_v=v^g[1];
     for(U ov=free;;ov=(ov-1)&free){
      K s=K(required|(ov<<16))|(K(prior_v)<<18);
      if(std::binary_search(history[col].begin(),history[col].end(),s)){
       prev.insert(s);graph[col].push_back({s,n,ov|(g[0]>>16)});}
      if(!ov)break;
     }
    }
   }
   auto &e=graph[col];std::sort(e.begin(),e.end());e.erase(std::unique(e.begin(),e.end()),e.end());edges+=e.size();next=std::move(prev);
  }
  assert(next.size()==1 && next.count(0));
  std::unordered_map<K,std::vector<U>> values;values[0]={0};
  for(unsigned col=0;col<w;col++){
   std::unordered_map<K,std::vector<U>> nextData;
   for(auto e:graph[col]){
    auto v=values.find(e.from);if(v==values.end())continue;
    auto &dest=nextData[e.to];for(U x:v->second)dest.push_back(x|(e.bits<<(2*col)));
   }
   for(auto &[state,v]:nextData){std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());}
   values=std::move(nextData);
  }
  assert(values.size()==ends[p.id].size());
  for(auto &[state,xs]:values){assert(ends[p.id].count(state));
   write32(out,p.id);write64(out,state);write32(out,xs.size());out.write((char*)xs.data(),xs.size()*sizeof(U));
   for(U x:xs)all.insert(x);total+=xs.size();peak=std::max(peak,K(xs.size()));}
 });
 std::cerr<<"PROJECT "<<w<<" endpoints "<<total<<" unique_edge_masks "<<all.size()<<" peak_per_endpoint "<<peak<<" viable_arcs "<<edges<<"\n";
}
int main(){
 unsigned n,m;std::cin>>n>>m;assert(n==554&&m==29451);
 auto l=read(n,3),r=read(m,4);Travel t;std::unordered_map<K,std::vector<unsigned short>> leftIndex;
 std::vector<std::unordered_set<K>> useL(n),useR(m);std::vector<Match> matches;std::unordered_set<U> labels;
 t.all(l,16,[&](const Profile& p,const auto& history){for(K s:history[16]){U a=s&EDGE,b=s>>18;leftIndex[key(a&F,b&F,protrude(a,b))].push_back(p.id);}});
 t.all(r,15,[&](const Profile& p,const auto& history){for(K s:history[15]){
  U b=s&EDGE,a=s>>18;if((b&F)&~p.columns[15])continue;
  U core16=F^(a&F),core17=p.columns[15]^(b&F),avail=15^protrude(a,b);
  for(U ov=avail;;ov=(ov-1)&avail){auto it=leftIndex.find(key(core16,core17,ov));if(it!=leftIndex.end()){
   K ls=K(core16|((ov&3)<<16))|(K(core17|((ov>>2)<<16))<<18);
   for(auto lid:it->second){matches.push_back({lid,(uint16_t)p.id,ls,s});useL[lid].insert(ls);useR[p.id].insert(s);labels.insert(lid*m+p.id);}}
   if(!ov)break;}
 }});
 assert(labels.size()==21277&&matches.size()==96533);
 {std::ofstream out("matches",std::ios::binary);for(auto z:matches){write32(out,z.lid);write32(out,z.rid);write64(out,z.ls);write64(out,z.rs);}}
 std::cerr<<"MATCHES "<<matches.size()<<"\n";
 cornerProjections(t,l,16,useL,"left");cornerProjections(t,r,15,useR,"right");
}
