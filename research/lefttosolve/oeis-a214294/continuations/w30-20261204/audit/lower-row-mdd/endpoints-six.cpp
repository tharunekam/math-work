#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <unordered_map>
#include <vector>
using U=uint32_t;using K=uint64_t;constexpr U F=(1u<<17)-1;
using T=std::unordered_map<K,uint8_t>;
struct Key{U w,b;K id;auto operator<=>(const Key&)const=default;};
struct Engine{
 std::array<std::vector<std::array<U,3>>,17> inc;std::map<Key,T> tables;
 Engine(){for(U r=0;r<15;r++)for(U a:{0u,2u})for(U b:{0u,2u}){
  std::array<U,3> g{};for(U i=0;i<3;i++)for(U j=0;j<3;j++)if(i==a||j==b)g[j]|=1u<<(r+i);
  for(U i=0;i<17;i++)if(g[0]&(1u<<i))inc[i].push_back(g);
 }}
 void fill(T& dst,U x,U y,U z,U h,U b){if(x==F){K k=y|(K(z)<<17);auto [it,ok]=dst.emplace(k,h);if(!ok&&h<it->second)it->second=h;return;}
  U row=std::countr_one(x);if(h<b)fill(dst,x|(1u<<row),y,z,h+1,b);for(auto g:inc[row])if(!(x&g[0])&&!(y&g[1])&&!(z&g[2]))fill(dst,x|g[0],y|g[1],z|g[2],h,b);
 }
 void batch(U w,U b,const std::set<K>& ks){
  using Dig=std::array<uint8_t,18>;std::vector<std::pair<Dig,K>> input;
  for(K k:ks){if(tables.count({w,b,k}))continue;Dig d{};for(U i=0;i<w+2;i++)d[i]=(k>>(2*i))&3;input.emplace_back(d,k);}
  std::sort(input.begin(),input.end());std::array<T,17> hist;Dig last{};bool first=true;K rec=0;
  for(auto [d,k]:input){U common=0;if(!first)while(common<w+2&&d[common]==last[common])common++;
   if(common<2){hist[0].clear();hist[0][d[0]|(K(d[1])<<17)]=0;}
   for(U j=common>2?common-2:0;j<w;j++){auto &out=hist[j+1];out.clear();for(auto [s,h]:hist[j])fill(out,s&F,s>>17,d[j+2],h,b);}
   tables[{w,b,k}]=hist[w];rec+=hist[w].size();first=false;last=d;
  }std::cerr<<"batch "<<w<<" "<<b<<" "<<input.size()<<" "<<rec<<"\n";
 }
 T merged(U w,U b,const std::vector<K>& ks){T out;for(K k:ks)for(auto [s,h]:tables.at({w,b,k})){
  auto [it,add]=out.emplace(s,h);if(!add&&h<it->second)it->second=h;}return out;}
};
struct DAG{
 using Q=std::array<U,4>;std::map<std::pair<U,Q>,U> intern;
 std::vector<Q> nodes{{},{}};std::vector<U> levels{0,0},roots;
 U build(const std::vector<std::pair<K,U>>& terms,U r){
  if(terms.empty())return 0;if(r==17){assert(terms.size()==1);return 32+terms[0].second;}
  std::array<std::vector<std::pair<K,U>>,4> bins;for(auto [k,h]:terms)bins[((k>>r)&1)+2*((k>>(17+r))&1)].emplace_back(k,h);
  Q q{};U off=31;for(U i=0;i<4;i++){q[i]=build(bins[i],r+1);if(q[i])off=std::min(off,q[i]%32);}
  for(U& x:q)if(x)x-=off;auto [it,added]=intern.emplace(std::pair{17-r,q},nodes.size());if(added){nodes.push_back(q);levels.push_back(17-r);}
  return it->second*32+off;
 }
 U save(const T& f,U b){if(f.empty()){roots.push_back(0);return b+1;}
  std::vector<std::pair<K,U>> items;for(auto [k,h]:f)items.emplace_back(k,h);U n=build(items,0);roots.push_back(n);return n%32;}
 void dump(){std::ofstream f("dag",std::ios::binary);auto wr=[&](U n){f.write((char*)&n,4);};wr(nodes.size());wr(roots.size());
  for(U i=0;i<nodes.size();i++){wr(levels[i]);for(auto x:nodes[i])wr(x);}for(auto r:roots)wr(r);}
};
struct C{U a,b,la,rb,lb,br;std::vector<K> l,r;bool live=true;};
int main(){
 U n;std::cin>>n;std::vector<C> cs(n);Engine e;DAG d;using Req=std::map<std::pair<U,U>,std::set<K>>;Req needs;
 for(auto& c:cs){U l,r;std::cin>>c.a>>c.b>>l>>r;c.l.resize(l);c.r.resize(r);for(auto &x:c.l){std::cin>>x;needs[{16,4}].insert(x);}for(auto& x:c.r){std::cin>>x;needs[{15,4}].insert(x);}}
 auto flush=[&](){for(auto& [wb,k]:needs)e.batch(wb.first,wb.second,k);needs.clear();};flush();U stop1=0,stop2=0,stop3=0,joined=0;K candidates=0;
 for(auto& c:cs){c.la=d.save(e.merged(16,4,c.l),4);c.rb=d.save(e.merged(15,4,c.r),4);if(c.la+c.rb>8){c.live=false;stop1++;continue;}c.lb=8-c.rb;needs[{16,c.lb}].insert(c.l.begin(),c.l.end());}flush();
 for(auto& c:cs)if(c.live){c.la=d.save(e.merged(16,c.lb,c.l),c.lb);if(c.la+c.rb>8){c.live=false;stop2++;continue;}c.br=8-c.la;needs[{15,c.br}].insert(c.r.begin(),c.r.end());}flush();
 for(auto& c:cs)if(c.live){auto L=e.merged(16,c.lb,c.l),R=e.merged(15,c.br,c.r);c.rb=d.save(R,c.br);if(c.la+c.rb>8){stop3++;continue;}joined++;
  K fixed=c.a|(K(c.b)<<17);int open=34-std::popcount(fixed);std::vector<std::pair<int,K>> ranks;
  for(auto [k,h]:R){K use=((k>>17)|((k&F)<<17))&~fixed;ranks.emplace_back(std::popcount(use)-int(h),use);}std::sort(ranks.rbegin(),ranks.rend());
  for(auto [k,h]:L){K use=k&~fixed;int s=std::popcount(use)-int(h);for(auto [v,m]:ranks){if(open-s-v>8)break;candidates++;assert(use&m);}}
 }
 d.dump();std::cout<<"COMPLETE "<<n<<" first "<<stop1<<" second "<<stop2<<" third "<<stop3<<" join "<<joined<<" eligible "<<candidates<<" nodes "<<d.nodes.size()-2<<" roots "<<d.roots.size()<<"\n";
}
