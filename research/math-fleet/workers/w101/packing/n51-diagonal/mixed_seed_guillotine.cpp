// Compute the complete guillotine closure of verified squares and bare oblongs
// on at most 63 labels. The square leaves may themselves be nonguillotine.
#include <cstdint>
#include <vector>
#include <algorithm>
#include <fstream>
#include <iostream>
#include <string>
#include <unordered_set>
#include <cmath>
#include <bit>
#include <stdexcept>
using Mask=std::uint64_t;
struct Rect {Mask m;int w,h,left,right,common;};
struct Edge{int id,extension;};
int main(int argc,char**argv){
 if(argc!=4)return 2;int n=std::stoi(argv[1]),cap=std::stoi(argv[2]);
 if(n<1||n>63||cap<1)return 2;
 std::ifstream input(argv[3]);if(!input)return 2;
 std::vector<Rect> q;std::vector<std::unordered_set<Mask>> seen(cap+1);
 std::vector<std::vector<Edge>> edges(cap+1);
 auto put=[&](Mask m,int w,int h,int i,int j,int c){
   if(w>h)std::swap(w,h);
   if(h>cap||!seen[w].insert(m).second)return;
   q.push_back({m,w,h,i,j,c});
 };
 for(int k=1;k<=n;++k)put(Mask{1}<<(k-1),k,k+1,-1,-1,k);
 std::unordered_set<Mask> known;
 std::string hex;
 while(input>>hex){
   Mask m=std::stoull(hex,nullptr,16);if((m>>n)||!m)continue;
   int area=0;for(Mask a=m;a;a&=a-1){int k=std::countr_zero(a)+1;area+=k*(k+1);}
   int s=static_cast<int>(std::sqrt(area));if(s*s!=area)throw std::runtime_error("non-square seed");
   put(m,s,s,-2,-1,0);known.insert(m);
 }
 std::uint64_t attempts=0;
 for(int i=0;i<static_cast<int>(q.size());++i){
   Rect a=q[i];
   if(a.w==a.h&&!known.contains(a.m))std::cout<<std::hex<<a.m<<std::dec<<" "<<a.w<<" "<<i<<std::endl;
   auto join=[&](int c,int e){if(e>=cap)return;for(Edge r:edges[c]){
       if(r.extension+e>cap)continue;++attempts;const Mask b=q[r.id].m;
       if(!(a.m&b))put(a.m|b,c,e+r.extension,i,r.id,c);
   }};
   join(a.w,a.h);if(a.w!=a.h)join(a.h,a.w);
   edges[a.w].push_back({i,a.h});if(a.w!=a.h)edges[a.h].push_back({i,a.w});
 }
 std::cerr<<"input "<<known.size()<<" rectangles "<<q.size()<<" compatible joins "<<attempts<<std::endl;
 std::ofstream dump("mixed-rectangle-proof.bin",std::ios::binary);
 for(const auto& r:q){dump.write(reinterpret_cast<const char*>(&r.m),sizeof r.m);for(int v:{r.w,r.h,r.left,r.right,r.common})dump.write(reinterpret_cast<const char*>(&v),sizeof v);}
}
