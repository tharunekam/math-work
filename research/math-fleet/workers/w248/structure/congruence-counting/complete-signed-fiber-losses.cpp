#include "compact-integral-fibers.hpp"
#include <array>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>

// For congruent bottom rows the determinant of two top rows, up to one
// global sign, is the determinant of the base tops plus their shear-offset
// difference. Enumerate every occupied pair of offsets at its true height.
struct Edge { uint64_t key; uint8_t h; };
static uint64_t endpointKey(int n, int sign, int a, int b, int c, int d){
 uint64_t key=0;for(int x:{a,b,c,d}){int r=sign*x%n;if(r<0)r+=n;key=key*n+r;}return key;
}
static void circles(CompactFibers& data, const std::vector<int>& moduli, const std::string& output) {
 const int limit=2*data.height, slope=limit/moduli.front();
 std::vector<std::vector<int>> divisors(limit+1);
 std::vector<std::vector<Edge>> edges(moduli.back()+1);
 for(int n:moduli){

  for(int g=n;g<=limit;g+=n)divisors[g].push_back(n);
 }
 auto order=data.order(false);
 std::vector<int> sorted(data.rows.size()),positions(data.rows.size());
 uint64_t totalPairs=0,totalHeights=0;
 for(int u=0;u<=slope;u++){
  if(u==1){std::vector<int>().swap(order);order=data.order(true);}
  for(int v=-slope;v<=slope;v++){
  if((!u&&v<=0)||std::gcd(u,abs(v))!=1)continue;
  const int scale=u?u:v,delta=scale*moduli.front();
  std::vector<int> bins(data.height*(u+abs(v))+2);
  auto cross=[&](int id){const Row&r=data.rows[abs(id)];return (id>0?1:-1)*(u*r.d-v*r.c);};
  for(int id:order){int g=cross(id);if(g>0)++bins[g];}
  int off=0;
  for(auto& b:bins){int t=b;b=off;off+=t;}
  for(int id:order){int g=cross(id);if(g>0){auto t=bins[g]++;sorted[t]=id;positions[t]=data.axis(id,u!=0);}}
  for(int g=1;g<(int)bins.size();g++){
   int low=bins[g-1],end=bins[g],start=low;
   if(end-low<2)continue;
   for(int i=low;i<end;i++){
    int pos=positions[i],lower=pos+delta;
    if(positions[end-1]<lower)break;
    while(positions[start]<lower)++start;
    int z=sorted[i];const auto& x=data.rows[abs(z)];
    for(int j=start;j<end;j++){
     int gap=(positions[j]-pos)/scale;const auto& ds=divisors[gap];if(ds.empty())continue;
     int t=sorted[j],sign=(z>0)==(t>0)?1:-1;const auto& y=data.rows[abs(t)];
     int64_t determinant=sign*(int64_t(x.b)*y.a-int64_t(x.a)*y.b);
     for(int n:ds){
      ++totalPairs;int e=int(determinant%n);if(e<0)e+=n;
      if(e>y.width && n-e>x.width)continue;
      totalHeights+=x.count*y.count;
      for(int a=0;a<x.count;a++){auto p=data.phases[x.begin+a];
       int need=e+p.off;if(need>=n)need-=n;if(need>y.width)continue;
       for(int b=0;b<y.count;b++){auto q=data.phases[y.begin+b];int len=p.h+q.h;
        if(q.off!=need)continue;
        for(int central:{1,-1}){
         int when=std::max(int(p.h)+(central<0&&!x.c?2:0),int(q.h)+(central*sign<0&&!y.c?2:0));
         if(when>data.K)continue;
         auto key=endpointKey(n,central,x.a+p.off*x.c,x.b+p.off*x.d,x.c,x.d);
         check(key==endpointKey(n,central*sign,y.a+q.off*y.c,y.b+q.off*y.d,y.c,y.d),"signed endpoint equality");
         edges[n].push_back({key,uint8_t(when)});
        }
       }
      }
     }
    }
   }
  }
  std::cerr<<"direction "<<u<<" "<<v<<" total congruent rows "<<totalPairs<<"\n";
 }
 }
 std::ofstream out(output+".new");
 out<<"{\"K\":"<<data.K<<",\"halfBall\":"<<data.total<<",\"rows\":"<<data.rows.size()-1<<",\"height\":"<<data.height<<",\"matches\":"<<totalPairs<<",\"offsetCandidates\":"<<totalHeights<<",\"first\":"<<moduli.front()<<",\"last\":"<<moduli.back()<<",\"levels\":"<<moduli.size()<<",\"losses\":[";
 bool comma=false;for(int n:moduli){
  auto& v=edges[n];if(v.empty())continue;
  std::sort(v.begin(),v.end(),[](const Edge& a,const Edge& b){return a.key<b.key||(a.key==b.key&&a.h<b.h);});
  std::array<uint64_t,33> loss{},pairs{},classes{};std::array<int,33> maximum{};
  for(size_t i=0;i<v.size();){
   size_t j=i;while(j<v.size()&&v[j].key==v[i].key)++j;
   size_t end=i;
   for(int h=v[i].h;h<=data.K;h++){
    while(end<j&&v[end].h<=h)++end;
    uint64_t p=end-i,m=uint64_t((1+std::sqrt(1+8.0*p))/2);
    check(m*(m-1)/2==p,"physical fiber must have a triangular pair count");
    loss[h]+=m-1;pairs[h]+=p;++classes[h];maximum[h]=std::max(maximum[h],int(m));
   }
   i=j;
  }
  if(comma)out<<',';comma=true;out<<"["<<n<<",[";
  bool first=true;for(int h=0;h<=data.K;h++)if(loss[h]){
   if(!first)out<<',';first=false;out<<'['<<h<<','<<loss[h]<<','<<pairs[h]<<','<<classes[h]<<','<<maximum[h]<<']';
  }out<<"]]";
 }
 out<<"]}\n";out.close();check(bool(out),"write circles");std::filesystem::rename(output+".new",output);
}
int main(int argc,char**argv){
 if(argc!=4)return 2;
 int k=std::stoi(argv[1]);std::ifstream in(argv[2]);std::vector<int> moduli;
 int n;while(in>>n)moduli.push_back(n);
 check(in.eof()&&!moduli.empty()&&std::is_sorted(moduli.begin(),moduli.end())&&std::adjacent_find(moduli.begin(),moduli.end())==moduli.end(),"modulus list");
 check(k>=2&&k<=32&&moduli.front()>2*k,"fiber cutoff");
 CompactFibers data(k,moduli.front(),moduli.back());circles(data,moduli,argv[3]);
}
