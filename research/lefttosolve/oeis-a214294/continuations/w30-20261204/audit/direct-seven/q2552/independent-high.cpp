#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <unordered_map>
#include <vector>
using U=uint32_t;using K=uint64_t;constexpr U F=65535;
using Table=std::unordered_map<U,uint8_t>;
struct Tile{U x,y,z;};
struct Query{K k;std::array<U,16> a;};
struct Solver{
 std::vector<std::vector<std::pair<U,U>>> groups;
 Solver():groups(F+1){
  std::vector<std::array<U,3>> v{{0,0,0}};
  for(int r=0;r<14;r++)for(int a:{0,2})for(int b:{0,2}){
   std::array<U,3> g{};for(int i=0;i<3;i++)for(int j=0;j<3;j++)if(i==a||j==b)g[j]|=1u<<(r+i);
   size_t n=v.size();for(size_t k=0;k<n;k++)if(!(v[k][0]&g[0])&&!(v[k][1]&g[1])&&!(v[k][2]&g[2]))v.push_back({v[k][0]|g[0],v[k][1]|g[1],v[k][2]|g[2]});
  }
  std::sort(v.begin(),v.end());v.erase(std::unique(v.begin(),v.end()),v.end());for(auto g:v)groups[g[0]].emplace_back(g[1],g[2]);
  std::cerr<<"GROUPS "<<v.size()<<"\n";
 }
 void fill(Table& out,U u,U v,U w,U spent,U cap){
  auto visit=[&](auto&& self,U free,U chosen,U depth)->void{
   for(auto [y,z]:groups[(F^u)^chosen])if(!(y&v)&&!(z&w)){U state=(v|y)|((w|z)<<16);
    auto [it,insert]=out.emplace(state,spent+depth);if(!insert&&it->second>spent+depth)it->second=spent+depth;
   }
   if(depth+spent==cap)return;while(free){U bit=free&-free;free^=bit;self(self,free,chosen|bit,depth+1);}
  };visit(visit,F^u,0,0);
 }
 std::map<std::array<U,10>,unsigned> lookup;std::vector<std::array<U,10>> patterns;
 std::map<std::pair<U,U>,std::vector<Table>> tab;
 unsigned add(const std::array<U,16>& full,U w,bool reverse){
  std::array<U,10> a{};for(U i=0;i<w+2;i++)a[i]=full[reverse?15-i:i];
  auto [it,fresh]=lookup.emplace(a,patterns.size());if(fresh)patterns.push_back(a);return it->second;
 }
 void batch(U w,U cap,const std::set<U>& ids){
  std::vector<U> order(ids.begin(),ids.end());std::sort(order.begin(),order.end(),[&](auto a,auto b){return patterns[a]<patterns[b];});
  auto& result=tab[{w,cap}];result.resize(patterns.size());std::array<Table,9> h;
  std::array<U,10> last{};bool first=true;K steps=0,viable=0,records=0;
  for(U id:order){auto& a=patterns[id];U same=0;if(!first)while(same<w+2&&a[same]==last[same])same++;U start=same>2?same-2:0;
   if(same<2){h[0].clear();h[0][a[0]|(a[1]<<16)]=0;}
   for(U c=start;c<w;c++){auto& out=h[c+1];out.clear();for(auto [s,k]:h[c])fill(out,s&F,s>>16,a[c+2],k,cap);steps++;}
   if(!h[w].empty()){viable++;records+=h[w].size();result[id]=h[w];}
   last=a;first=false;
  }std::cerr<<"BATCH "<<w<<" "<<cap<<" inputs "<<ids.size()<<" viable "<<viable<<" final "<<records<<" steps "<<steps<<"\n";
 }
};
std::array<U,16> blocked(K k){U e=k>>32,s=k;std::array<U,16>a{};for(U i=0;i<16;i++)for(U j=0;j<2;j++){
 if((e>>(2*i+j))&1)a[15-j]|=1u<<i;if((s>>(2*i+j))&1)a[i]|=1u<<(15-j);
 }return a;}
K canon(K k){return std::min(k,(k<<32)|(k>>32));}
struct Q{K k;U l,r,f8,f9;int la,ra;bool viable=false;};
int main(int argc,char** argv){
 if(argc==3&&std::string(argv[1])=="show"){std::ifstream f(argv[2]);std::cout<<f.rdbuf();return 0;}
 std::ifstream f("needed",std::ios::binary);std::set<K> keys;std::vector<std::pair<K,K>> needs;
 for(K p,q;f.read((char*)&p,8);){f.read((char*)&q,8);assert(f);p=canon(p);q=canon(q);if(p>q)std::swap(p,q);keys.insert(p);keys.insert(q);needs.emplace_back(p,q);}
 std::sort(needs.begin(),needs.end());needs.erase(std::unique(needs.begin(),needs.end()),needs.end());
 Solver sol;std::vector<Q> qs;std::set<U> ls,rs;
 for(K k:keys){auto b=blocked(k);U l=sol.add(b,7,false),r=sol.add(b,7,true);ls.insert(l);rs.insert(r);qs.push_back({k,l,r,b[7],b[8],0,0});}
 std::cerr<<"INPUT queries "<<keys.size()<<" combos "<<needs.size()<<" left "<<ls.size()<<" right "<<rs.size()<<"\n";
 ls.insert(rs.begin(),rs.end());sol.batch(7,2,ls);
 auto mincost=[&](U w,U cap,U id){int h=cap+1;for(auto [s,k]:sol.tab.at({w,cap})[id])h=std::min(h,int(k));return h;};
 std::map<std::pair<U,U>,std::set<U>> pending;K rejected=0;
 for(auto& q:qs){q.la=mincost(7,2,q.l);q.ra=mincost(7,2,q.r);
  if(q.la+q.ra>5){rejected++;continue;}
  if(5-q.ra>2)pending[{7,5-q.ra}].insert(q.l);if(5-q.la>2)pending[{7,5-q.la}].insert(q.r);
 }
 std::cerr<<"PREBOUND "<<rejected<<"\n";
 for(auto& [wc,ids]:pending)sol.batch(wc.first,wc.second,ids);
 K pairs=0,collide=0,feasible=0;std::set<K> good;std::ofstream report("high-outcomes");
 for(auto& q:qs){if(q.la+q.ra<=5){U cl=std::max(2,5-q.ra),cr=std::max(2,5-q.la);
  auto &left=sol.tab.at({7,cl})[q.l],&right=sol.tab.at({7,cr})[q.r];
  for(auto [a,ha]:left){if(q.viable)break;U x=a&F,y=a>>16;
   for(auto [b,hb]:right){U z=b>>16,w=b&F;
    if(ha+hb+std::popcount(F^(x|z))+std::popcount(F^(y|w))>5)continue;pairs++;
    if((x&z)!=q.f8||(y&w)!=q.f9){collide++;continue;}q.viable=true;break;
   }
  }
 }if(q.viable){good.insert(q.k);feasible++;}report<<q.k<<" "<<q.viable<<"\n";}
 K both=0,one=0;std::ofstream survivors("surviving-couples");
 for(auto [p,q]:needs){bool a=good.count(p),b=good.count(q);if(a&&b){both++;survivors<<p<<" "<<q<<"\n";}else if(a||b)one++;}
 std::cerr<<"HIGH feasible "<<feasible<<" eligible_until_first "<<pairs<<" collide "<<collide<<" couples "<<needs.size()<<" one "<<one<<" both "<<both<<"\n";
 report.close();survivors.close();std::system("sha256sum high-outcomes surviving-couples");
}
