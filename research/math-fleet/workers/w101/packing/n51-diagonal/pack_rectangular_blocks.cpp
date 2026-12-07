#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>
#include <tuple>
using M=std::uint64_t;
constexpr int S=176;
struct T {M labels;int w,h;};
struct P {int i,x,y,w,h;};
struct Pack {
 std::vector<T> t;std::vector<P> placed,result;
 std::array<int,S> floor{};std::uint64_t visits=0,limit;bool partial=false,solved=false;
 explicit Pack(std::uint64_t budget):limit(budget){}
 void run(M left,int first){
   if(visits>=limit){partial=true;return;}++visits;
   if(!left){for(int y:floor)if(y!=S)return;solved=true;result=placed;return;}
   std::bitset<S+1> sums(1);
   for(M v=left;v;v&=v-1){auto p=t[std::countr_zero(v)];sums|=(sums<<p.w)|(sums<<p.h);}
   std::array<int,S> starts{},depths{};std::array<int,S+1> maxH{};
   int stack=0;int x0=0,y0=S,span=S+1;
   for(int x=0;x<=S;++x){
     int d=x<S?S-floor[x]:0,st=x;if(!sums[d])return;
     while(stack&&depths[stack-1]>d){
       --stack;st=starts[stack];int h=depths[stack],w=x-st;if(!sums[w])return;
       maxH[w]=std::max(maxH[w],h);
     }
     if(d&&(!stack||depths[stack-1]<d)){starts[stack]=st;depths[stack++]=d;}
   }
   for(int w=S-1;w>0;--w)maxH[w]=std::max(maxH[w],maxH[w+1]);
   for(M v=left;v;v&=v-1){auto p=t[std::countr_zero(v)];if(maxH[p.w]<p.h && maxH[p.h]<p.w)return;}
   for(int x=0;x<S;){int y=floor[x],r=x+1;while(r<S&&floor[r]==y)++r;
     if(y<S && (y<y0||(y==y0&&r-x<span))){x0=x;y0=y;span=r-x;}x=r;
   }
   // Two equal-size atoms are interchangeable. Their masks are kept for reconstruction.
   int oldW=0,oldH=0;
   for(M v=left;v;v&=v-1){
     int i=std::countr_zero(v);const auto p=t[i];
     if(p.w==oldW&&p.h==oldH)continue;
     oldW=p.w;oldH=p.h;
     for(int turn=0;turn<(p.w==p.h?1:2);++turn){
       int w=turn?p.w:p.h,h=turn?p.h:p.w;
       if(w>span||y0+h>S||(!placed.size()&&w<h))continue;
       bool corner=(x0==0||x0+w==S)&&(y0==0||y0+h==S);
       if(!placed.empty()&&corner&&p.w*p.h>first)continue;
       for(int x=x0;x<x0+w;++x)floor[x]=y0+h;
       placed.push_back({i,x0,y0,w,h});run(left^(M{1}<<i),placed.size()==1?w*h:first);placed.pop_back();
       for(int x=x0;x<x0+w;++x)floor[x]=y0;
       if(solved||partial)return;
     }
   }
 }
};
int main(int argc,char**argv){if(argc!=2)return 2;std::uint64_t limit=std::stoull(argv[1]);int id,n;
 while(std::cin>>id>>n){
   Pack p(limit);int area=0;M inv=0;
   for(int i=0;i<n;++i){T t;std::cin>>std::hex>>t.labels>>std::dec>>t.w>>t.h;if(inv&t.labels)return 2;inv|=t.labels;area+=t.w*t.h;p.t.push_back(t);}
   if(area!=S*S||n>51)return 2;
   std::sort(p.t.begin(),p.t.end(),[](T a,T b){return std::tuple(-a.w*a.h,a.w,a.h,a.labels)<std::tuple(-b.w*b.h,b.w,b.h,b.labels);});
   p.run((M{1}<<n)-1,0);std::cout<<id<<" "<<p.visits<<" "<<(p.solved?"witness":p.partial?"partial":"exhausted");
   if(p.solved)for(auto q:p.result)std::cout<<" "<<std::hex<<p.t[q.i].labels<<std::dec<<","<<q.x<<","<<q.y<<","<<q.w<<","<<q.h;
   std::cout<<"\n";
 }
}

