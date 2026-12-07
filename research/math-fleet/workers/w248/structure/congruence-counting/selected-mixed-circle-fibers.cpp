#include "compact-integral-fibers.hpp"
#include <filesystem>
#include <fstream>
#include <iostream>
#include <numeric>

// For congruent bottom rows the determinant of two top rows, up to one
// global sign, is the determinant of the base tops plus their shear-offset
// difference. Enumerate every occupied pair of offsets at its true height.
static void circles(CompactFibers& data, const std::vector<int>& moduli, const std::string& output) {
 const int limit=2*data.height, slope=limit/moduli.front();
 std::vector<std::vector<int>> divisors(limit+1);
 std::vector<std::vector<uint8_t>> radii(moduli.back()+1);
 for(int n:moduli){
  radii[n].assign(1+n/2,255);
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
      ++totalPairs;int e=int(determinant%n);if(e<0)e+=n;auto& ring=radii[n];
      totalHeights+=x.count*y.count;
      for(int a=0;a<x.count;a++){auto p=data.phases[x.begin+a];
       for(int b=0;b<y.count;b++){auto q=data.phases[y.begin+b];int w=e+p.off-q.off;
        if(w<0)w+=n;else if(w>=n)w-=n;
        int centered=std::min(w,n-w);
        ring[centered]=std::min<uint8_t>(ring[centered],p.h+q.h);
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
 out<<"{\"K\":"<<data.K<<",\"halfBall\":"<<data.total<<",\"rows\":"<<data.rows.size()-1<<",\"height\":"<<data.height<<",\"matches\":"<<totalPairs<<",\"comparisons\":"<<totalHeights<<",\"circles\":[";
 for(int n:moduli){if(n!=moduli.front())out<<',';out<<"["<<n<<",[";
  const auto& ring=radii[n];
  for(size_t j=0;j<ring.size();j++){if(j)out<<',';out<<(ring[j]==255?-1:int(ring[j]));}
  out<<"]]";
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
