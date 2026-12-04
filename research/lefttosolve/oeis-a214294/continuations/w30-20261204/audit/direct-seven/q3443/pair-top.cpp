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
 std::array<std::vector<std::array<U,3>>,65536> groups;
 Travel(){
  std::vector<K> src{0};
  for(unsigned r=0;r<16;r++)for(unsigned a:{0u,2u})for(unsigned b:{0u,2u}){
   K t=0;for(unsigned i=0;i<3;i++)for(unsigned j=0;j<3;j++)if(i==a||j==b)t|=K(1)<<(j*18+r+i);
   auto lim=src.size();for(size_t i=0;i<lim;i++)if(!(src[i]&t))src.push_back(src[i]|t);
  }
  std::sort(src.begin(),src.end());src.erase(std::unique(src.begin(),src.end()),src.end());assert(src.size()==307573);
  for(K x:src)groups[x&F].push_back({U(x&EDGE),U((x>>18)&EDGE),U(x>>36)});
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
   term+=history[width].size();fn(p,history[width]);last=p.columns;first=false;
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
int main(){
 unsigned n,m;std::cin>>n>>m;assert(n==554&&m==29451);
 auto left=read(n,3),right=read(m,4);Travel travel;
 using B=std::bitset<554>;std::unordered_map<K,B> index;K occurrences=0;auto t=std::chrono::steady_clock::now();
 travel.all(left,16,[&](const Profile& p,const std::vector<K>& states){for(auto s:states){U u=s&EDGE,v=s>>18;index[key(u&F,v&F,protrude(u,v))].set(p.id);}});
 std::cerr<<"LEFT_KEYS "<<index.size()<<"\n";
 travel.all(right,15,[&](const Profile& p,const std::vector<K>& states){
  B possible;U goal17=p.columns[15];for(auto s:states){
   U abs17=s&EDGE,abs16=s>>18;if((abs17&F)&~goal17)continue;
   U r16=F^(abs16&F),r17=goal17^(abs17&F);unsigned open=15^protrude(abs16,abs17);
   for(unsigned ov=open;;ov=(ov-1)&open){auto it=index.find(key(r16,r17,ov));if(it!=index.end())possible|=it->second;if(!ov)break;}
  }
  if(possible.any()){for(unsigned i=0;i<n;i++)if(possible[i]){std::cout<<i<<" "<<p.id<<"\n";occurrences++;}}
 });
 std::cerr<<"UPPER_PAIRS "<<occurrences<<" SECONDS "<<std::chrono::duration<double>(std::chrono::steady_clock::now()-t).count()<<"\n";
}
