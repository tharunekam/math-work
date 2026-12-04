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
 std::array<std::vector<Tile>,16> incident;
 Solver(){for(U r=0;r<14;r++)for(U a:{0u,2u})for(U b:{0u,2u}){
  U v[3]{};for(U j=0;j<3;j++)for(U i=0;i<3;i++)if(i==a||j==b)v[j]|=1u<<(r+i);
  for(U i=0;i<16;i++)if(v[0]&(1u<<i))incident[i].push_back({v[0],v[1],v[2]});
 }}
 void fill(Table& out,U u,U v,U w,U spent,U cap){
  if(u==F){U state=v|(w<<16);auto [it,added]=out.emplace(state,spent);
   if(!added&&spent<it->second)it->second=spent;return;}
  U i=std::countr_one(u);if(spent<cap)fill(out,u|(1u<<i),v,w,spent+1,cap);
  for(auto t:incident[i])if(!(t.x&u)&&!(t.y&v)&&!(t.z&w))fill(out,u|t.x,v|t.y,w|t.z,spent,cap);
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
 for(K k:keys){auto b=blocked(k);U l=sol.add(b,8,false),r=sol.add(b,6,true);ls.insert(l);rs.insert(r);qs.push_back({k,l,r,b[8],b[9],0,0});}
 std::cerr<<"INPUT queries "<<keys.size()<<" combos "<<needs.size()<<" left "<<ls.size()<<" right "<<rs.size()<<"\n";
 sol.batch(8,2,ls);sol.batch(6,2,rs);
 auto mincost=[&](U w,U cap,U id){int h=cap+1;for(auto [s,k]:sol.tab.at({w,cap})[id])h=std::min(h,int(k));return h;};
 std::map<std::pair<U,U>,std::set<U>> pending;K rejected=0;
 for(auto& q:qs){q.la=mincost(8,2,q.l);q.ra=mincost(6,2,q.r);
  if(q.la+q.ra>5){rejected++;continue;}
  if(5-q.ra>2)pending[{8,5-q.ra}].insert(q.l);if(5-q.la>2)pending[{6,5-q.la}].insert(q.r);
 }
 std::cerr<<"PREBOUND "<<rejected<<"\n";
 for(auto& [wc,ids]:pending)sol.batch(wc.first,wc.second,ids);
 K pairs=0,collide=0,feasible=0;std::set<K> good;std::ofstream report("high-outcomes");
 for(auto& q:qs){if(q.la+q.ra<=5){U cl=std::max(2,5-q.ra),cr=std::max(2,5-q.la);
  auto &left=sol.tab.at({8,cl})[q.l],&right=sol.tab.at({6,cr})[q.r];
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
