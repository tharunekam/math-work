#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <vector>
using namespace std;
constexpr int n = 2187;
int plus7(int a, int b) {
  int c=0, t=1;
  for (int i=0;i<7;i++,a/=3,b/=3,t*=3) c+=t*((a+b)%3);
  return c;
}
int main(int argc,char**argv){
  if(argc!=2)return 2;
  ifstream input(argv[1]);
  array<int,n> defect,neg; defect.fill(-1);
  int x,y;
  while(input>>x>>y)defect[x]=y;
  for(int i=0;i<n;i++)neg[i]=plus7(i,i);
  vector<int16_t> table(n*n,-1);
  for(int a=0;a<n;a++)for(int b=0;b<n;b++){
    int d=defect[plus7(a,neg[b])];
    if(d>=0)table[n*a+b]=plus7(neg[plus7(a,b)],d);
  }
  array<int,n> stamp{};int id=0, max_hull=0;
  for(int a=1;a<n;a++)if(defect[a]>=0 && a<neg[a])for(int b=1;b<n;b++){
    if(b==a)continue;
    ++id;array<int,28> points={0,a,b};array<array<int,3>,25> path{};int m=3;
    stamp[0]=stamp[a]=stamp[b]=id;
    for(int i=1;i<m && m<28;i++)for(int j=0;j<i && m<28;j++){
      int u=points[i],v=points[j],z=table[n*u+v];
      if(z<0 || stamp[z]==id)continue;
      stamp[z]=id;path[m-3]={u,v,z};points[m++]=z;
    }
    max_hull=max(max_hull,m);
    if(m==28){
      cout<<"{\"seed\":[0,"<<a<<","<<b<<"],\"tested\":"<<id<<",\"size_at_least\":28,\"steps\":[";
      bool first=true;for(auto e:path){if(!first)cout<<",";first=false;cout<<"["<<e[0]<<","<<e[1]<<","<<e[2]<<"]";}
      cout<<"]}\n";return 0;
    }
  }
  cout<<"{\"tested\":"<<id<<",\"max_hull_with_defined_pairs\":"<<max_hull<<"}\n";
}
