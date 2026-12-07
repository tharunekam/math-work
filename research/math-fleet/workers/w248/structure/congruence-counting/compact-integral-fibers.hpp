#pragma once
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <stdexcept>
#include <vector>

struct Mat {int a,b,c,d;};
struct Row {int16_t c=0,d=0,a=0,b=0;int begin=0;uint8_t width=0,count=0;};
struct Phase {uint8_t off,h;};
static void check(bool ok,const char* message){if(!ok)throw std::runtime_error(message);}
static int fib(int n){int a=0,b=1;while(n--){int t=a+b;a=b;b=t;}return a;}
static Mat turn(Mat x){return {x.b,-x.a,x.d,-x.c};}
static Mat shift(Mat x,int e){return {x.a,x.b+e*x.a,x.c,x.d+e*x.c};}

// Index the bottom rows on the first traversal and store their top-row
// offsets on a second traversal. No list of all integral matrices is kept.
struct CompactFibers {
 int K,minN,maxN,height=0,total;
 std::vector<Row> rows;
 std::vector<Phase> phases;
 explicit CompactFibers(int k,int lo,int hi):K(k),minN(lo),maxN(hi),total(2*fib(k+4)-6){
  const int nr=2*fib(K+1);int tableSize=1;
  while(tableSize*0.76<nr+1)tableSize*=2;
  std::vector<int> table(tableSize);rows.reserve(nr+1);rows.emplace_back();
  auto address=[&](int c,int d){
   uint32_t key=uint32_t(c)*65536+d+32768;
   key=(key^(key>>16))*0x85ebca6bu;key=(key^(key>>13))*0xc2b2ae35u;
   uint32_t t=(key^(key>>16))&(tableSize-1);
   while(table[t]&&(rows[table[t]].c!=c||rows[table[t]].d!=d))t=(t+1)&(tableSize-1);
   return t;
  };
  auto offset=[](const Row& r,Mat x){
   int e=r.c?(x.a-r.a)/r.c:(x.b-r.b)/r.d;
   check(r.a+e*r.c==x.a&&r.b+e*r.d==x.b,"integral affine offset");return e;
  };
  ball([&](Mat x,int){
   uint32_t t=address(x.c,x.d);int i=table[t];
   if(!i){
    i=table[t]=int(rows.size());Row r;r.c=x.c;r.d=x.d;r.a=x.a;r.b=x.b;rows.push_back(r);
    height=std::max({height,std::abs(x.c),std::abs(x.d)});
   }
   auto& r=rows[i];int e=offset(r,x),w=r.width;
   if(e<0){w-=e;r.a=x.a;r.b=x.b;}else w=std::max(e,w);
   check(w<=2*K&&r.count<2*K+1,"finite shear width");r.width=w;++r.count;
  });
  check(int(rows.size())==nr+1,"primitive row count");
  int start=0;for(int i=1;i<=nr;i++){auto& r=rows[i];r.begin=start;start+=r.count;check(r.count<=r.width+1,"affine row capacity");}
  check(start==total,"half-ball size");phases.resize(total);
  std::vector<uint8_t> used(nr+1);
  ball([&](Mat x,int h){
   int i=table[address(x.c,x.d)];check(i>0,"second traversal");auto& r=rows[i];
   int j=used[i]++,e=offset(r,x);check(j<r.count&&e>=0&&e<=r.width,"occupied offset");
   phases[r.begin+j]={uint8_t(e),uint8_t(h)};
  });
  for(int i=1;i<=nr;i++)check(used[i]==rows[i].count,"fiber occupancy");
 }
 template<class Emit> void ball(Emit emit) const {
  int count=0;auto add=[&](Mat x,int h){if(h>K)return;
   if(x.c<0||(!x.c&&x.d<0))x={-x.a,-x.b,-x.c,-x.d};
   check(std::max({std::abs(x.a),std::abs(x.b),std::abs(x.c),std::abs(x.d)})<=32767,"integral coordinate range");emit(x,h);++count;
  };
  auto visit=[&](auto&& self,Mat a,int h,int s)->void{
   if(h>=K)return;
   Mat x=shift(a,s),y=turn(x);add(x,h+1);add(y,h+2);self(self,x,h+1,s);
   if(h+2>K)return;
   Mat z=shift(y,s),w=turn(z);add(w,h+2);add(z,h+3);self(self,w,h+2,-s);
  };
  Mat I{1,0,0,1};add(I,0);add(turn(I),1);visit(visit,I,0,1);visit(visit,I,0,-1);check(count==total,"complete integral ball");
 }
 int axis(int i,bool x) const {const auto& r=rows[std::abs(i)];return (i>0?1:-1)*(x?r.c:r.d);}
 std::vector<int> order(bool x) const {
  std::vector<int> bins(2*height+1),out(2*(rows.size()-1));
  for(int i=1;i<(int)rows.size();i++){++bins[height+axis(i,x)];++bins[height-axis(i,x)];}
  int off=0;for(auto& b:bins){int n=b;b=off;off+=n;}
  for(int i=1;i<(int)rows.size();i++){out[bins[height+axis(i,x)]++]=i;out[bins[height-axis(i,x)]++]=-i;}return out;
 }
};
