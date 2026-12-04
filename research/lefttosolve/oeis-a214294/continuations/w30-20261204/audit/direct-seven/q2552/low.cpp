#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using U=uint32_t;using K=uint64_t;
constexpr U F=(1u<<17)-1,B=1u<<19,E=B-1;
struct G{U x,y,z;K j;};
struct Grid{
 std::vector<std::vector<G>> grp[4];
 Grid(){for(unsigned q=0;q<4;q++){
  unsigned c=q?13+q:0;std::vector<std::pair<K,K>> gs{{0,0}};
  for(unsigned r=0;r<17;r++)for(unsigned a:{0u,2u})for(unsigned b:{0u,2u}){
   K shape=0,J=0;bool nw=false,se=false;
   for(unsigned i=0;i<3;i++)for(unsigned j=0;j<3;j++)if(i==a||j==b){
    shape|=K(1)<<(19*j+r+i);nw|=(r+i<=16&&c+j<=16);se|=(r+i>=16&&c+j>=16);}
   if(!nw)continue;
   if(se){assert(r>=14&&c>=14);J=K(1)<<(4*((r-14)*3+c-14)+a+b/2);}
   size_t lim=gs.size();for(size_t i=0;i<lim;i++)if(!(gs[i].first&shape))
    gs.emplace_back(gs[i].first|shape,gs[i].second|J);
  }
  std::sort(gs.begin(),gs.end());gs.erase(std::unique(gs.begin(),gs.end()),gs.end());grp[q].resize(F+1);
  for(auto [shape,J]:gs)grp[q][shape&F].push_back({U(shape&E),U((shape>>19)&E),U(shape>>38),J});
 }}
 template<class FN>void moves(U col,U target,K state,FN cb){
  U u=state&E,v=state>>19;if((u&F)&~target)return;
  for(auto g:grp[col<14?0:col-13][target&~u])if(!(g.x&u)&&!(g.y&v))
   cb(K(v|g.y)|(K(g.z)<<19),U((u|g.x)>>17),g.j);
 }
 struct Rel{U east,south;K j;auto operator<=>(const Rel&)const=default;};
 std::set<Rel> output;K path=0;
 void one(std::array<U,2> holes){
  std::array<U,17> req;req.fill(F);for(U v:holes)req[v%16]^=1u<<(v/16);
  std::array<std::vector<K>,18> front;front[0]={0};
  for(U c=0;c<17;c++){
   std::unordered_set<K> next;for(K s:front[c])moves(c,req[c],s,[&](K n,U b,K j){next.insert(n);});
   front[c+1]={next.begin(),next.end()};
  }
  std::array<std::unordered_set<K>,18> back;back[17]={front[17].begin(),front[17].end()};
  for(int c=16;c>=0;c--)for(K s:front[c])moves(c,req[c],s,[&](K n,U b,K j){if(back[c+1].count(n))back[c].insert(s);});
  auto rec=[&](auto&& self,U c,K s,U south,K J)->void{
   if(c==17){U east=0,lo=s&E,hi=s>>19;
    for(U r=0;r<16;r++)east|=(((lo>>r)&1)|(((hi>>r)&1)<<1))<<(2*r);
    output.insert({east,south,J});path++;return;}
   moves(c,req[c],s,[&](K n,U bits,K j){if(back[c+1].count(n))self(self,c+1,n,c<16?south|(bits<<(2*c)):south,J|j);});
  };rec(rec,0,0,0,0);
 }
};
K flip(K J){K out=0;for(U i=0;i<36;i++)if((J>>i)&1)out|=K(1)<<(35-i);return out;}
unsigned common_ne(K J){
 unsigned cells=0;for(U id=0;id<36;id++)if((J>>id)&1){
  U r=14+id/12,c=14+id/4%3,a=2*((id/2)%2),b=2*(id%2);
  for(U i=0;i<3;i++)for(U j=0;j<3;j++)if((i==a||j==b)&&r+i>=14&&r+i<=15&&c+j>=17&&c+j<=18)
   cells|=1u<<(2*(r+i-14)+c+j-17);
 }
 return cells;
}
unsigned overlap(U east,U south){
 unsigned v=0;
 for(U dr=0;dr<2;dr++)for(U dc=0;dc<2;dc++){
  unsigned e=(east>>(2*(14+dr)+dc))&1;unsigned s=(south>>(2*(15-dc)+1-dr))&1;
  v|=(e&s)<<(2*dr+dc);
 }return v;
}
int main(){
 Grid s;for(auto p:std::vector<std::array<U,2>>{{0,2},{0,32},{3,50},{35,48}}){s.one(p);std::cerr<<"LOW "<<p[0]<<","<<p[1]<<" cumulative "<<s.output.size()<<" paths "<<s.path<<"\n";}
 std::map<K,std::vector<Grid::Rel>> bins;
 std::ofstream rel("low-relations");for(auto z:s.output){bins[z.j].push_back(z);rel<<z.east<<" "<<z.south<<" "<<z.j<<"\n";}rel.close();
 K matched=0,coll=0,area=0;std::set<K> high;std::vector<std::pair<K,K>> ar;
 for(auto &[j,group]:bins){assert(j);auto it=bins.find(flip(j));if(it==bins.end())continue;
  for(auto a:group)for(auto b:it->second){matched++;
   U overlap1=overlap(a.east,b.south),overlap2=overlap(b.east,a.south);
   if(overlap1!=common_ne(j)||overlap2!=common_ne(b.j))continue;coll++;
   if((std::popcount(a.east)+std::popcount(b.south)-std::popcount(overlap1))%5!=1||
      (std::popcount(b.east)+std::popcount(a.south)-std::popcount(overlap2))%5!=1)continue;
   area++;K q=K(a.east)<<32|b.south,p=K(b.east)<<32|a.south;high.insert(p);high.insert(q);if(p>q)std::swap(p,q);ar.emplace_back(p,q);
  }
 }
 std::sort(ar.begin(),ar.end());ar.erase(std::unique(ar.begin(),ar.end()),ar.end());
 std::ofstream out("needed",std::ios::binary);for(auto [p,q]:ar){out.write((char*)&p,8);out.write((char*)&q,8);}
 std::cerr<<"CENSUS signatures "<<bins.size()<<" low "<<s.output.size()<<" matched "<<matched<<" consistent "<<coll<<" areas "<<area<<" distinct_combo "<<ar.size()<<" high_instances "<<high.size()<<"\n";
}
