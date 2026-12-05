#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_set>
#include <vector>
using M=std::uint64_t;
struct R{M mask; int w,h,left,right,common;};
struct Pl{int k,x,y,w,h;};
struct D{int id,x,y,w,h;};
struct Choice{int bits; D d;};
struct Library{
 std::vector<R> a;
 std::array<std::unordered_set<M>,177> seen;
 std::array<std::vector<std::pair<int,int>>,177> edge;
 std::array<std::vector<int>,177*177> by;
 void add(M mask,int w,int h,int l,int r,int common){
  if(w>h)std::swap(w,h);
  if(h>176 || !seen[w].insert(mask).second)return;
  by[w*177+h].push_back(static_cast<int>(a.size()));
  a.push_back({mask,w,h,l,r,common});
 }
 Library(){
  for(int k=1;k<=51;k++)add(M{1}<<(k-1),k,k+1,-1,-1,0);
  for(std::size_t i=0;i<a.size();++i){
   const R p=a[i];
   for(int o=0;o<(p.w==p.h?1:2);o++){
    int c=o?p.h:p.w, n=o?p.w:p.h;
    for(auto [j,b]:edge[c])
     if(n+b<=176 && !(p.mask&a[j].mask))add(p.mask|a[j].mask,c,n+b,static_cast<int>(i),j,c);
   }
   edge[p.w].push_back({i,p.h});
   if(p.w!=p.h)edge[p.h].push_back({i,p.w});
  }
 }
 void emit(int id,int x,int y,int w,int h,std::vector<Pl>& out) const{
  auto p=a[id];if(p.left<0){out.push_back({static_cast<int>(std::bit_width(p.mask)),x,y,w,h});return;}
  R l=a[p.left]; int ex=l.w==p.common?l.h:l.w;
  if(h==p.common){emit(p.left,x,y,ex,h,out);emit(p.right,x+ex,y,w-ex,h,out);}
  else{emit(p.left,x,y,w,ex,out);emit(p.right,x,y+ex,w,h-ex,out);}
 }
 const std::vector<int>& donors(int w,int h) const{return by[std::min(w,h)*177+std::max(w,h)];}
};

struct Residual {
 const Library& lib;
 std::uint64_t nodes=0,budget; bool partial=false;
 int offset,width; std::array<int,126> floor{};
 std::vector<Pl> placed;
 const M startUsed; std::unordered_set<M> results;
 explicit Residual(const Library& lib,int id,int w,M used,std::uint64_t budget)
    :lib(lib),budget(budget),offset(w),width(126-w),startUsed(used|lib.a[id].mask) {
    std::fill(floor.begin()+100-offset,floor.begin()+width,1);
    lib.emit(id,0,92,w,34,placed);
 }
 static M spans(M mask){
    M v=1;
    for(;mask;mask&=mask-1){
      int k=std::countr_zero(mask)+1; v |= (v<<k)|(v<<(k+1));
    }
    return v;
 }
 static bool attainable(M sums,int d){return d>=64 || ((sums>>d)&1);}
 void visit(M labels,M used){
    if(nodes>=budget){partial=true;return;}++nodes;
    int y=34,x=-1,span=width+1;
    for(int l=0;l<width;){
      int r=l+1;while(r<width&&floor[r]==floor[l])++r;
      if(floor[l]<34 && (floor[l]<y || (floor[l]==y && r-l<span))){x=l;y=floor[l];span=r-l;}
      l=r;
    }
    if(x<0){
      if(results.insert(used).second){
        std::cout<<"square "<<std::hex<<used<<std::dec;
        for(auto t:placed) std::cout<<" "<<t.k<<","<<t.x<<","<<t.y<<","<<t.w<<","<<t.h;
        std::cout<<"\n";
      }
      return;
    }
    if(34-y<34)labels &= (M{1}<<(34-y))-1;
    M lengths=spans(labels);
    std::array<int,126> starts{},depths{};
    int count=0,total=0,region=0,maxLabel=0,regionMax=0;
    for(int col=0;col<=width;++col) {
      const int depth=col<width?34-floor[col]:0;
      if(!attainable(lengths,depth))return;
      int start=col;
      while(count && depths[count-1]>depth) {
        --count;start=starts[count];
        int w=col-start,h=depths[count];
        if(!attainable(lengths,w))return;
        regionMax=std::max(regionMax,std::min(w,h)-(w==h));
      }
      if(depth && (!count || depths[count-1]<depth)) {starts[count]=start;depths[count++]=depth;}
      region+=depth;total+=depth;
      if(!depth && region){
        if(region&1)return;
        int area=0;
        for(M b=labels & ((M{1}<<regionMax)-1);b;b&=b-1){int k=std::countr_zero(b)+1;area+=k*(k+1);}
        if(area<region)return;
        maxLabel=std::max(maxLabel,regionMax);region=0;regionMax=0;
      }
    }
    labels &= (M{1}<<maxLabel)-1;
    // A subset of the geometrically feasible inventory must supply the remaining area.
    std::array<M,35> words{};words[0]=1;int target=total/2;
    for(M b=labels;b && !(words[target/64] & (M{1}<<(target%64)));b&=b-1){
      const int k=std::countr_zero(b)+1,a=k*(k+1)/2; if(a>target)continue;
      const int shift=a/64,off=a%64;
      for(int j=target/64;j>=shift;--j) {
        M v=words[j-shift]<<off;
        if(off && j>shift)v|=words[j-shift-1]>>(64-off);
        words[j]|=v;
      }
    }
    if(!(words[target/64] & (M{1}<<(target%64))))return;
    for(M b=labels;b;){
      const int k=std::bit_width(b); M tile=M{1}<<(k-1); b^=tile;
      const M next=labels^tile;
      M lengthsNext=spans(next);
      for(int o=0;o<2;++o){
        const int w=k+o,h=k+1-o,top=y+h;
        if(w>span || top>34 || !attainable(lengthsNext,span-w) || !attainable(lengthsNext,34-top))continue;
        std::fill_n(floor.begin()+x,w,top);placed.push_back({k,offset+x,92+y,w,h});
        visit(next,used|tile);placed.pop_back();std::fill_n(floor.begin()+x,w,y);
        if(partial)return;
      }
    }
 }
};
int main(int argc,char** argv){
 if(argc!=4)return 2;
 int low=std::stoi(argv[1]),hi=std::stoi(argv[2]);auto budget=std::stoull(argv[3]);
 Library lib; M reserved=0;for(int k:{1,2,25,26,40,41,43,48,51})reserved|=M{1}<<(k-1);
 for(int w=hi;w>=low;--w)for(int id:lib.donors(w,34)){
   if(lib.a[id].mask&reserved)continue;
   Residual s(lib,id,w,reserved,budget);s.visit(((M{1}<<34)-1)&~s.startUsed,s.startUsed);
   std::cout<<"terminal "<<w<<" "<<std::hex<<lib.a[id].mask<<std::dec<<" "<<s.nodes<<" "<<s.partial<<" "<<s.results.size()<<"\n";
 }
}
