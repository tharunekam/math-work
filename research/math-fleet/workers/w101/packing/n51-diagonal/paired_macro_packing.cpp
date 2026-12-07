#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>
#include <tuple>
using M=std::uint64_t;
constexpr int bound=216;
struct T {M labels;int w,h;};
struct P {int i,x,y,w,h;};
struct Pack {
 std::vector<T> t;std::vector<P> placed,result;
 int S; std::array<int,bound> floor{};std::uint64_t visits=0,limit;bool partial=false,solved=false;
 explicit Pack(int s,std::uint64_t budget):S(s),limit(budget){}
 void run(M left,int first){
   if(visits>=limit){partial=true;return;}++visits;
   if(!left){for(int x=0;x<S;++x)if(floor[x]!=S)return;solved=true;result=placed;return;}
   std::bitset<bound+1> sums(1);
   for(M v=left;v;v&=v-1){auto p=t[std::countr_zero(v)];sums|=(sums<<p.w)|(sums<<p.h);}
   std::array<int,bound> starts{},depths{};std::array<int,bound+1> maxH{};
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

struct Trial{
 int unmatched,small,large;std::uint64_t budget,partitions=0,balanced=0,geometries=0,loNodes=0,hiNodes=0,loPartial=0,hiPartial=0,loPositive=0,solutions=0;std::vector<T> all;std::array<int,27> cumulative{};
 Trial(int k,int a,int b,std::uint64_t l):unmatched(k),small(a),large(b),budget(l){
   for(int i=1;i<=51;){if(i==k){all.push_back({M{1}<<(i-1),i,i+1});++i;}else{all.push_back({M{3}<<(i-1),i+1,2*(i+1)});i+=2;}}
   for(int i=0;i<26;++i)cumulative[i+1]=cumulative[i]+all[i].w*all[i].h;
 }
 bool sign(M m){
   std::bitset<1600> possible(1);int total=0;
   for(M v=m;v;v&=v-1){auto [labels,w,h]=all[std::countr_zero(v)];int z=(w%2)?h/2:(h%2)?w/2:0;total+=z;possible|=possible<<z;}
   return total%2==0&&possible[total/2];
 }
 void run(M m,int area,int count){
   if(!area){++partitions;const M full=(M{1}<<26)-1,rest=full^m;
     if(!sign(m)||!sign(rest))return;++balanced;
     Pack a(small,budget),b(large,budget);
     for(int i=25;i>=0;--i){auto t=all[i];if(m&(M{1}<<i)){if(t.h>small)return;a.t.push_back(t);}else{if(t.h>large)return;b.t.push_back(t);}}
     ++geometries;a.run((M{1}<<a.t.size())-1,0);loNodes+=a.visits;loPartial+=a.partial;if(!a.solved)return;
     ++loPositive;b.run((M{1}<<b.t.size())-1,0);hiNodes+=b.visits;hiPartial+=b.partial;
     std::cout<<"small "<<std::hex<<m<<std::dec<<" "<<b.visits<<" "<<b.solved<<" "<<b.partial;
     for(auto t:a.result)std::cout<<" "<<std::hex<<a.t[t.i].labels<<std::dec<<","<<t.x<<","<<t.y<<","<<t.w<<","<<t.h;std::cout<<"\n";
     if(b.solved){++solutions;std::cout<<"large "<<std::hex<<m<<std::dec;for(auto t:b.result)std::cout<<" "<<std::hex<<b.t[t.i].labels<<std::dec<<","<<t.x<<","<<t.y<<","<<t.w<<","<<t.h;std::cout<<"\n";}
     return;}
   if(!count||area<0||cumulative[count]<area)return;
   auto t=all[count-1];run(m,area,count-1);run(m|(M{1}<<(count-1)),area-t.w*t.h,count-1);
 }
};
int main(int argc,char**argv){if(argc!=5)return 2;int k=std::stoi(argv[1]),small=std::stoi(argv[2]),large=std::stoi(argv[3]);Trial d(k,small,large,std::stoull(argv[4]));
 if(d.sign((M{1}<<26)-1))d.run(0,small*small,26);std::cout<<"result "<<k<<" "<<small<<" "<<large<<" "<<d.partitions<<" "<<d.balanced<<" "<<d.geometries<<" "<<d.loNodes<<" "<<d.hiNodes<<" "<<d.loPartial<<" "<<d.hiPartial<<" "<<d.loPositive<<" "<<d.solutions<<"\n";
}
