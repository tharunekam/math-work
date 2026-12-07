#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

// Count congruent signed integral endpoint pairs by the later of their two heights.
// Each primitive bottom row has an affine integer fiber of top rows. For a pair
// of congruent bottom rows the two fibers have only one relative translation
// modulo n. Test this translation against their actual offset intervals first.
struct Mat { int a,b,c,d; };
static Mat turn(Mat x){return {x.b,-x.a,x.d,-x.c};}
static Mat shift(Mat x,int s){return {x.a,x.b+s*x.a,x.c,x.d+s*x.c};}
static void check(bool ok,const char* what){if(!ok)throw std::runtime_error(what);}
static int fib(int n){int a=0,b=1;while(n--){int t=a+b;a=b;b=t;}return a;}
struct Row {int16_t c=0,d=0,a=0,b=0;int begin=0;uint8_t width=0,count=0;};
struct Point {int16_t a,b;int prev;uint8_t h;};
struct Phase {uint8_t off,h;};
using U64=uint64_t;
struct Census {
 int K,minN,maxN,height=0,total=0,tableSize=1;
 std::vector<int> table,head;
 std::vector<Point> points;
 std::vector<Row> rows;
 std::vector<Phase> phases;
 Census(int k,int low,int high):K(k),minN(low),maxN(high){
  const int expected=2*fib(K+4)-6,nr=2*fib(K+1);
  while(tableSize*.76<nr+1)tableSize*=2;
  table.resize(tableSize);head.reserve(nr+1);head.push_back(0);
  rows.reserve(nr+1);rows.emplace_back();points.reserve(expected+1);points.push_back({});
  Mat I{1,0,0,1};add(I,0);add(turn(I),1);visit(I,0,1);visit(I,0,-1);
  check((int)points.size()==expected+1&&(int)rows.size()==nr+1,"integral ball size");
  total=expected;std::vector<int>().swap(table);
  phases.reserve(expected);
  for(int i=1;i<=nr;i++){
   Row& r=rows[i];int j0=head[i];const auto seed=points[j0];int minOff=0,maxOff=0,m=j0;
   for(int j=j0;j;j=points[j].prev){int e=offset(r,seed,points[j]);if(e<minOff){minOff=e;m=j;}maxOff=std::max(maxOff,e);}
   r.a=points[m].a;r.b=points[m].b;r.begin=phases.size();
   check(maxOff-minOff<=2*K,"parabolic isometric fiber width");r.width=maxOff-minOff;
   for(int j=j0;j;j=points[j].prev){const auto z=points[j];phases.push_back({uint8_t(offset(r,points[m],z)),z.h});}
   r.count=phases.size()-r.begin;check(r.count>0&&r.count<=r.width+1,"fiber occupancy");
  }std::vector<Point>().swap(points);std::vector<int>().swap(head);
 }
 static int offset(const Row&r,const Point& p,const Point& q){int e=r.c?(q.a-p.a)/r.c:(q.b-p.b)/r.d;check(p.a+e*r.c==q.a&&p.b+e*r.d==q.b,"fiber slope");return e;}
 void add(Mat A,int h){if(h>K)return;if(A.c<0||(!A.c&&A.d<0))A={-A.a,-A.b,-A.c,-A.d};
  check(std::max({abs(A.a),abs(A.b),abs(A.c),abs(A.d)})<=32767,"coordinate capacity");
  height=std::max({height,abs(A.c),abs(A.d)});uint32_t key=uint32_t(A.c)*65536+A.d+32768;
  key=(key^(key>>16))*0x85ebca6bu;key=(key^(key>>13))*0xc2b2ae35u;uint32_t t=(key^(key>>16))&(tableSize-1);
  while(table[t]&&(rows[table[t]].c!=A.c||rows[table[t]].d!=A.d))t=(t+1)&(tableSize-1);
  int j=table[t];if(!j){j=rows.size();table[t]=j;Row r;r.c=A.c;r.d=A.d;rows.push_back(r);head.push_back(0);}
  int i=points.size();points.push_back({int16_t(A.a),int16_t(A.b),head[j],uint8_t(h)});head[j]=i;
 }
 void visit(Mat A,int r,int s){if(r>=K)return;auto x=shift(A,s),y=turn(x);add(x,r+1);add(y,r+2);visit(x,r+1,s);if(r+2>K)return;auto z=shift(y,s),w=turn(z);add(w,r+2);add(z,r+3);visit(w,r+2,-s);}
 int axis(int id,bool x)const{const auto& r=rows[abs(id)];return (id>0?1:-1)*(x?r.c:r.d);}
 std::vector<int> order(bool x)const{std::vector<int> bins(2*height+1),out(2*(rows.size()-1));
  for(int i=1;i<(int)rows.size();i++){++bins[height+axis(i,x)];++bins[height-axis(i,x)];}
  int off=0;for(auto& b:bins){int n=b;b=off;off+=n;}
  for(int i=1;i<(int)rows.size();i++){out[bins[height+axis(i,x)]++]=i;out[bins[height-axis(i,x)]++]=-i;}return out;
 }
 void scan(const std::string& folder,int from,int through){
  int max=std::min(maxN,2*height),slope=2*height/minN;std::vector<std::vector<int>> div(2*height+1);
  for(int n=minN;n<=max;n++)for(int g=n;g<=2*height;g+=n)div[g].push_back(n);
  auto byX=order(true),byY=order(false);std::vector<int> sorted(rows.size()),positions(rows.size());
  for(int u=from;u<=std::min(through,slope);u++){
   auto file=folder+"/signed-fiber-pairs-k"+std::to_string(K)+"-from-"+std::to_string(minN)+"-to-"+std::to_string(maxN)+"-u"+std::to_string(u)+".json";
   if(std::filesystem::exists(file))continue;
   std::vector<U64> counts(size_t(max+1)*(K+1));U64 matches=0,physicalTests=0,compatible=0,pairs=0;
   std::vector<int> vs;
   for(int v=-slope;v<=slope;v++)if((u||v>0)&&std::gcd(u,abs(v))==1){
    vs.push_back(v);const int scale=u?u:v,delta=scale*minN;const auto &order=u?byX:byY;std::vector<int> bins(height*(u+abs(v))+2);
    auto cross=[&](int id){const Row&r=rows[abs(id)];return (id>0?1:-1)*(u*r.d-v*r.c);};
    for(int id:order){int g=cross(id);if(g>0)++bins[g];}
    int off=0;for(auto &b:bins){int t=b;b=off;off+=t;}
    for(int id:order){int g=cross(id);if(g>0){auto t=bins[g]++;sorted[t]=id;positions[t]=axis(id,u!=0);}}
    for(int g=1;g<(int)bins.size();g++){
     int low=bins[g-1],end=bins[g];if(end-low<2)continue;
     int last=positions[end-1],start=low;
     for(int i=low;i<end;i++){int pos=positions[i],lim=pos+delta;if(last<lim)break;while(positions[start]<lim)++start;
      const int z=sorted[i];const Row& x=rows[abs(z)];
      for(int j=start;j<end;j++){int gap=(positions[j]-pos)/scale;const auto& ds=div[gap];if(ds.empty())continue;
       const int t=sorted[j],rel=(z>0)==(t>0)?1:-1;const Row& y=rows[abs(t)];
       const int64_t phase=int64_t(rel)*(int64_t(x.b)*y.a-int64_t(x.a)*y.b);
       for(int n:ds){matches++;physicalTests+=x.count*y.count;int e=int(phase%n);if(e<0)e+=n;
        // Seek v-u = e modulo n in [-width(x),width(y)].
        int d=e;while(d-n>=-x.width)d-=n;
        for(;d<=y.width;d+=n){compatible++;for(int a=0;a<x.count;a++){const auto A=phases[x.begin+a];int b=A.off+d;if(b<0||b>y.width)continue;
         for(int j=0;j<y.count;j++){const auto B=phases[y.begin+j];if(B.off!=b)continue;
          if(x.c&&y.c){counts[n*(K+1)+std::max(A.h,B.h)]+=2;pairs+=2;}
          else for(int s:{1,-1}){int h=std::max(A.h+(s<0&&!x.c?2:0),B.h+(s*rel<0&&!y.c?2:0));if(h<=K){++counts[n*(K+1)+h];++pairs;}}
         }}}
       }
      }
     }
    }
   }
   std::ofstream out(file+".new");out<<"{\"K\":"<<K<<",\"minN\":"<<minN<<",\"maxN\":"<<maxN<<",\"u\":"<<u<<",\"projectiveHalfBall\":"<<total<<",\"primitiveRows\":"<<rows.size()-1<<",\"rowHeight\":"<<height<<",\"v\":[";
   for(size_t i=0;i<vs.size();i++){if(i)out<<',';out<<vs[i];}
   out<<"],\"rowMatches\":"<<matches<<",\"unprunedMatrixPairs\":"<<physicalTests<<",\"compatibleFiberOffsets\":"<<compatible<<",\"signedPairs\":"<<pairs<<",\"levels\":[";
   bool first=true;for(int n=minN;n<=max;n++){
    auto b=counts.begin()+size_t(n)*(K+1);if(std::all_of(b,b+K+1,[](U64 v){return v==0;}))continue;
    if(!first)out<<',';first=false;out<<'['<<n<<",[";bool one=true;for(int j=0;j<=K;j++)if(b[j]){if(!one)out<<',';one=false;out<<'['<<j<<','<<b[j]<<']';}out<<"]]";
   }out<<"]}\n";out.close();check(bool(out),"checkpoint write");std::filesystem::rename(file+".new",file);
   std::cerr<<u<<" directions "<<vs.size()<<" row pairs "<<matches<<" signed coincidences "<<pairs<<'\n';
  }
 }
};
int main(int argc,char** argv){if(argc!=7)return 2;int k=std::stoi(argv[1]),n0=std::stoi(argv[2]),n1=std::stoi(argv[3]);check(k>=2&&k<=32&&n0>2*k&&n1>=n0,"unsupported input");Census(k,n0,n1).scan(argv[4],std::stoi(argv[5]),std::stoi(argv[6]));}
