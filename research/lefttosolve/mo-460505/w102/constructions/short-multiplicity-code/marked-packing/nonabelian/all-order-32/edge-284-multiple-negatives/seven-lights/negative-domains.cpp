#include <array>
#include <vector>
#include <fstream>
#include <iostream>
#include <algorithm>
#include <cstdint>
using namespace std;
constexpr int N=6561;
struct Add{vector<uint16_t>plus;array<int,N> n{},c{};
 Add():plus(N*N){for(int a=0;a<N;a++)for(int b=0;b<N;b++)plus[a*N+b]=(a%3+b%3)%3+3*plus[(a/3)*N+b/3];for(int i=0;i<N;i++){n[i]=plus[i*N+i];c[i]=min(i,n[i]);}}
 int p(int x,int y)const{return plus[x*N+y];}
 int cp(int x,int y)const{return c[p(x,y)];}
};
struct Layout{array<vector<int>,15> blocks;};
int classify(const Add&G,const Layout& L,const vector<int>&x){
 array<uint16_t,N> own{};array<unsigned char,N> marked{},forbid{};array<uint16_t,15>known{};
 vector<int> ext;int hpos=0;
 for(int i=0;i<(int)x.size();i++){marked[x[i]]=1;ext.push_back(x[i]);}
 for(int i=0;i<(int)x.size();i++)for(int j=0;j<i;j++){
  forbid[G.cp(x[i],x[j])]=1;forbid[G.cp(x[i],G.n[x[j]])]=1;
 }
 array<array<int,13>,15> spans;
 for(int b=0;b<15;b++){const auto &B=L.blocks[b];if(B.size()<3)continue;
  const int a=x[B[0]],c=x[B[1]],d=x[B[2]];int seen=0;
  for(int i:{0,a,G.n[a]})for(int j:{0,c,G.n[c]})for(int k:{0,d,G.n[d]}){
   int z=G.p(G.p(i,j),k);if(z&&G.c[z]==z){spans[b][seen++]=z;own[z]|=1u<<b;}
  }
  if(seen!=13)return 0;
  for(int j=0;j<(int)x.size();j++)if(own[x[j]]&(1u<<b)){
   known[b]++;
   if(j<13&&find(B.begin(),B.end(),j)==B.end())return 0;
  }
  if(known[b]>4)return 0;
 }
 for(int i=0;i<15;i++)if(L.blocks[i].size()>=3){
  uint16_t intersect=0;
  for(int z:spans[i])if(own[z]!=(1u<<i)){
   uint16_t others=own[z]^(1u<<i);
   if(intersect&others)return 1;intersect|=others;
   if(!marked[z]){if(forbid[z])return 1;ext.push_back(z);marked[z]=2;}
   if(marked[z]==2)known[i]++;
  }
  if(known[i]>4)return 1;
 }
 for(int i=0;i<(int)ext.size();i++)for(int j=0;j<i;j++){
  if(marked[G.cp(ext[i],ext[j])]||marked[G.cp(ext[i],G.n[ext[j]])])return 1;
 }
 // A known plane can only own a nonshort on a forced secant if it contains both endpoints.
 array<int16_t,N>lineMax{},lineEnd{};lineMax.fill(-1);
 for(int i=0;i<6;i++)for(int j=0;j<(int)ext.size();j++)if(i!=j){
  int a=ext[i],b=ext[j];uint16_t same=own[a]&own[b];
  for(int t:{G.cp(a,b),G.cp(a,G.n[b])}){
   if(own[t]&~same)return 2;
   if(lineMax[t]>=0&&lineMax[t]!=i){
    int old=lineMax[t],other=ext[lineEnd[t]];
    uint16_t bothMax=own[ext[old]]&own[a];
    if(bothMax&&!(bothMax&own[b]&own[other]))return 3;
   }
   lineMax[t]=i;lineEnd[t]=j;
  }
 }
 (void)hpos;return 4;
}


int main(int argc,char**argv){if(argc!=4)return 2;Add g;ifstream file(argv[1]),signs(argv[2]);ofstream f(argv[3]);
 vector<Layout>L;for(;;){int k;if(!(file>>k))break;Layout M;for(int i=0;i<15;i++){if(i)file>>k;M.blocks[i].resize(k);for(int&x:M.blocks[i])file>>x;}L.push_back(M);}
 int sh,w,d,r;vector<int>x(14);int rows=0;uint64_t counts=0;
 while(signs>>sh>>w>>d>>r){for(int j=0;j<13;j++)signs>>x[j];f<<rows++;
  for(int u=1;u<2187;u++)if(g.c[u]==u&&find(x.begin(),x.begin()+13,u)==x.begin()+13){
    x[13]=u;if(classify(g,L.at(sh),x)==4){f<<' '<<u;counts++;}}
  f<<'\n';
 }cout<<rows<<' '<<counts<<'\n';}
