// For a pair of fragment planes with an exterior separation, any three shared
// points must form a line. Compare every such required line to all signed joins.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
constexpr int N=2187,F=3481;
struct Required {int f,x,h,y,z,a,b,s;};
void show(const Required& p){cout<<" "<<p.f<<" "<<p.x<<" "<<p.h<<" "<<p.y<<" "<<p.z<<" "<<p.a<<" "<<p.b<<" "<<p.s;}
int main(int argc,char**argv){
 if(argc!=5)throw runtime_error("usage: scan geometry45 first.tsv second.tsv projected-flags.bin");
 array<int16_t,N>T;ifstream geom(argv[1],ios::binary);geom.read((char*)T.data(),2*N);if(!geom)throw runtime_error("native defects");
 vector<unsigned char>B(F*N);ifstream fi(argv[4],ios::binary);fi.read((char*)B.data(),B.size());if(!fi||fi.peek()!=EOF)throw runtime_error("invalid flags");
 vector<uint16_t>A(N*N);array<int,N>neg,rep;
 for(int x=0;x<N;x++)for(int y=0;y<N;y++)A[x*N+y]=(x+y)%3+3*A[(x/3)*N+y/3];
 auto add=[&](int x,int y){return (int)A[x*N+y];};for(int x=0;x<N;x++){neg[x]=add(x,x);rep[x]=min(x,neg[x]);}
 auto sub=[&](int x,int y){return add(x,neg[y]);};
 for(int i=2;i<=3;i++){ifstream in(argv[i]);int d,s,n=0;while(in>>d>>s){
  if(d!=rep[d]||(T[d]>=0&&T[d]!=s))throw runtime_error("inconsistent host");
  T[d]=T[neg[d]]=s;n++;}if(n!=13||!in.eof())throw runtime_error("incomplete host");}
 vector<vector<int>>points(F);for(int i=0;i<F*N;i++)if(B[i]==1)points[i/N].push_back(i%N);
 map<int,vector<pair<int,int>>> triples;
 for(int f=0;f<F;f++){
  const auto& P=points[f];
  for(int i=1;i<(int)P.size();i++)for(int j=0;j<i;j++){
   int x=P[i],y=P[j],d=rep[sub(x,y)],s=T[d];
   if(s>=0){int z=sub(s,add(x,y));if(B[N*f+z]==2){cout<<"join "<<f<<" "<<x<<" "<<y<<" "<<z<<" "<<d<<" "<<s<<"\n";return 0;}}
  }
  for(int i=2;i<(int)P.size();i++)for(int j=1;j<i;j++)for(int k=0;k<j;k++){
   array<int,3> tri{P[i],P[j],P[k]},keys;for(int m=0;m<3;m++){
    int a=sub(tri[(m+1)%3],tri[m]),b=sub(tri[(m+2)%3],tri[m]);if(a>b)swap(a,b);keys[m]=a*N+b;}
   int key=*min_element(keys.begin(),keys.end());for(int m=0;m<3;m++)if(keys[m]==key)triples[key].emplace_back(f,tri[m]);
  }
 }
 long long comparisons=0,separated=0;map<int,Required> needed;
 for(const auto& [key,pairs]:triples){
  int a=key/N,b=key%N,s=add(a,b);array<int,3> axes{rep[a],rep[b],rep[sub(a,b)]};
  for(int i=1;i<(int)pairs.size();i++)for(int j=0;j<i;j++){
   auto [f,x]=pairs[i];auto [h,y]=pairs[j];if(f==h&&x==y)continue;comparisons++;int outside=-1,shift=sub(y,x);
   for(int z:points[f])if(B[h*N+add(z,shift)]==2){outside=z;break;}
   if(outside<0){for(int z:points[h])if(B[f*N+sub(z,shift)]==2){outside=z;break;}
    if(outside<0)continue;swap(f,h);swap(x,y);}
   separated++;Required w{f,x,h,y,outside,a,b,s};
   for(int d:axes){if(T[d]>=0&&T[d]!=s){cout<<"known "<<d<<" "<<T[d];show(w);cout<<"\n";return 0;}
    auto it=needed.find(d);if(it!=needed.end()&&it->second.s!=s){cout<<"incompatible "<<d;show(it->second);show(w);cout<<"\n";return 0;}
    needed.emplace(d,w);
   }
  }
 }
 for(int f=0;f<F;f++){const auto& P=points[f];for(int i=1;i<(int)P.size();i++)for(int j=0;j<i;j++){
  int x=P[i],y=P[j],d=rep[sub(x,y)];auto it=needed.find(d);if(it==needed.end())continue;
  int z=sub(it->second.s,add(x,y));if(B[f*N+z]==2){cout<<"three "<<d<<" "<<f<<" "<<x<<" "<<y<<" "<<z;show(it->second);cout<<"\n";return 0;}
 }}
 set<pair<int,int>> lines;for(const auto& [d,w]:needed)if(T[d]<0){int l=min({rep[w.a],rep[w.b],rep[sub(w.a,w.b)]});
  if(lines.emplace(l,w.s).second){cout<<"forced "<<l;show(w);cout<<"\n";}}
 cout<<"bounded "<<comparisons<<" "<<separated<<" "<<lines.size()<<"\n";
}
