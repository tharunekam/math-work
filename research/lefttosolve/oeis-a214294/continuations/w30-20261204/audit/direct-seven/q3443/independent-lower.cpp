#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <iomanip>
#include <unordered_map>
#include <unordered_set>
#include <vector>
#include <chrono>
using U=uint32_t;using K=uint64_t;
constexpr U F=(1u<<17)-1;
using Cost=std::unordered_map<K,uint8_t>;
U read32(std::ifstream& f){U x;f.read((char*)&x,4);assert(f);return x;}
K read64(std::ifstream& f){K x;f.read((char*)&x,8);assert(f);return x;}
K combine(U id,K s){return (K(id)<<36)|s;}
using Joins=std::unordered_map<K,std::vector<U>>;
Joins readPorts(const char* path){
 std::ifstream f(path,std::ios::binary);Joins out;while(f.peek()!=EOF){
  U id=read32(f);K state=read64(f);U n=read32(f);auto &ls=out[combine(id,state)];ls.resize(n);
  f.read((char*)ls.data(),n*4);assert(f);
 }return out;
}
struct T{U x,y,z;};
struct Lower{
 std::array<std::vector<T>,17> inc;std::vector<std::vector<std::pair<U,U>>> byFirst;
 Lower(){for(U r=0;r<15;r++)for(U a:{0u,2u})for(U b:{0u,2u}){
   U v[3]{};for(U i=0;i<3;i++)for(U j=0;j<3;j++)if(i==a||j==b)v[j]|=1u<<(r+i);
   for(U i=0;i<17;i++)if((v[0]>>i)&1)inc[i].push_back({v[0],v[1],v[2]});
 }}
 void initGroups(){std::vector<std::array<U,3>> g{{0,0,0}};
  for(U r=0;r<15;r++)for(U a:{0u,2u})for(U b:{0u,2u}){
   std::array<U,3> t{};for(U j=0;j<3;j++)for(U i=0;i<3;i++)if(j==b||i==a)t[j]|=1u<<(r+i);
   auto n=g.size();for(size_t k=0;k<n;k++)if(!(g[k][0]&t[0])&&!(g[k][1]&t[1])&&!(g[k][2]&t[2]))g.push_back({g[k][0]|t[0],g[k][1]|t[1],g[k][2]|t[2]});
  }
  std::sort(g.begin(),g.end());g.erase(std::unique(g.begin(),g.end()),g.end());assert(g.size()==145927);
  byFirst.resize(F+1);for(auto t:g)byFirst[t[0]].emplace_back(t[1],t[2]);
 }
 void fill(Cost& out,U u,U v,U w,U spent,U cap){
  if(byFirst.empty())initGroups();
  U free=F^u;for(U x=free;;x=(x-1)&free){U holes=free^x;
   if(!(holes&1) && spent+std::popcount(holes)<=cap){
    for(auto [y,z]:byFirst[x])if(!(y&v)&&!(z&w)){K s=K(v|y)|(K(w|z)<<17);U total=spent+std::popcount(holes);
      auto [it,added]=out.emplace(s,total);if(!added&&total<it->second)it->second=total;
    }
   }if(!x)break;
  }
 }
 using Tables=std::unordered_map<K,Cost>;
 Tables batch(const std::unordered_set<K>& inputs,U width,U cap){
  struct Item{K key;std::array<unsigned char,18> c;};std::vector<Item> pq;Tables live;
  for(K key:inputs){Item a{key,{}};for(unsigned i=0;i<width+2;i++)a.c[i]=(key>>(2*i))&3;pq.push_back(a);}
  std::sort(pq.begin(),pq.end(),[](auto& x,auto& y){return x.c<y.c;});
  std::array<Cost,17> hist;std::array<unsigned char,18> last{};bool first=true;K steps=0,peak=0,total=0;
  for(auto &item:pq){
    U same=0;if(!first)while(same<width+2&&last[same]==item.c[same])same++;
    U start=same>2?same-2:0;
    if(same<2){hist[0].clear();hist[0][item.c[0]|K(item.c[1])<<17]=0;}
    for(unsigned c=start;c<width;c++){Cost &dst=hist[c+1];dst.clear();for(auto [s,h]:hist[c])fill(dst,s&F,s>>17,item.c[c+2],h,cap);steps++;peak=std::max(peak,K(dst.size()));}
    if(!hist[width].empty()){live[item.key]=hist[width];total+=hist[width].size();}
    last=item.c;first=false;
  }
  std::cerr<<"LOWER_SIDE "<<width<<" inputs "<<pq.size()<<" viable "<<live.size()<<" steps "<<steps<<" peak "<<peak<<" final "<<total<<"\n";
  return live;
 }
};
std::string maskhex(K left,K right){
 unsigned __int128 bits=0;
 for(unsigned c=0;c<33;c++){
  unsigned b=c<18?(left>>(2*c))&3:(right>>(2*(32-c)))&3;
  bits|=(static_cast<unsigned __int128>(b&1)<<c)|(static_cast<unsigned __int128>(b>>1)<<(33+c));
 }
 std::string out(17,'0');for(int j=16;j>=0;j--){out[j]="0123456789abcdef"[unsigned(bits&15)];bits>>=4;}return out;
}
int main(int argc,char** argv){
 if(argc==3&&std::string(argv[1])=="show"){std::ifstream f(argv[2]);std::cout<<f.rdbuf();return 0;}
 auto l=readPorts("left"),r=readPorts("right");std::vector<std::pair<K,K>> masks;std::unordered_set<K> left,right;
 {std::ifstream f("matches",std::ios::binary);while(f.peek()!=EOF){
   U li=read32(f),ri=read32(f);K ls=read64(f),rs=read64(f);
   U b16=((ls>>16)&3)|((rs>>34)&3),b17=((ls>>34)&3)|((rs>>16)&3);
   auto& lx=l.at(combine(li,ls));auto& rx=r.at(combine(ri,rs));
   for(U x:lx){K a=x|(K(b16)<<32)|(K(b17)<<34);left.insert(a);
    for(U y:rx){K b=y|(K(b17)<<30)|(K(b16)<<32);masks.emplace_back(a,b);right.insert(b);}}
 }}
 auto occurrences=masks.size();std::sort(masks.begin(),masks.end());masks.erase(std::unique(masks.begin(),masks.end()),masks.end());
 std::cerr<<"UPPER_MASKS "<<masks.size()<<" occurrences "<<occurrences<<" left "<<left.size()<<" right "<<right.size()<<"\n";
 Lower solver;auto la=solver.batch(left,16,4), rb=solver.batch(right,15,3);
 std::ofstream coverage("coverage.tsv"), terminal("terminal.tsv"), conflicts("conflicts.tsv");
 K joined=0,candidates=0,collide=0,valid=0;K first=0,second=0;
 for(auto [ak,bk]:masks){auto h=maskhex(ak,bk);auto al=la.find(ak),br=rb.find(bk);if(al==la.end()){first++;coverage<<h<<" L\n";continue;}if(br==rb.end()){second++;coverage<<h<<" R\n";continue;}joined++;K e0=candidates,co0=collide;coverage<<h<<" J\n";
  U fixed16=(ak>>32)&3,fixed17=(ak>>34)&3;
  assert(fixed16==((bk>>32)&3)&&fixed17==((bk>>30)&3));
  for(auto [a,ha]:al->second)for(auto [b,hb]:br->second){
    U a16=a&F,a17=a>>17,b17=b&F,b16=b>>17;
    bool clear=true,touch=false;
    unsigned hright=hb,collision_row=0,collision_col=0;
    for(unsigned i=0;i<17;i++)for(unsigned col:{16u,17u}){
      U aa=col==16?a16:a17,bb=col==16?b16:b17,fix=col==16?fixed16:fixed17;
      bool ac=(aa>>i)&1, bc=(bb>>i)&1, occupied=ac||bc;
      if(ac&&bc&&!((fix>>i)&1)&&!touch){touch=true;collision_row=16+i;collision_col=col;}
      if(!occupied){if(!i||col==16)clear=false;else hright++;}
    }
    if(!clear||hright>3)continue;
    candidates++;
    if(touch){collide++;conflicts<<h<<' '<<a<<' '<<b<<' '<<unsigned(ha)<<' '<<unsigned(hb)<<' '<<collision_row<<' '<<collision_col<<"\n";continue;}
    valid++;
  }
  terminal<<h<<' '<<al->second.size()<<' '<<br->second.size()<<' '<<candidates-e0<<' '<<collide-co0<<"\n";
 }
 assert(masks.size()==985178 && first==947092 && second==37721 && joined==365 && candidates==40 && collide==40 && valid==0);
 coverage.close();terminal.close();conflicts.close();std::system("sha256sum coverage.tsv terminal.tsv conflicts.tsv");
 std::cerr<<"JOIN first "<<first<<" second "<<second<<" joined "<<joined<<" eligible "<<candidates<<" collide "<<collide<<" valid "<<valid<<"\n";
 assert(valid==0);
}
