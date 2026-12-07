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
struct Layout{array<vector<int>,10> blocks;};
int classify(const Add&G,const Layout& L,const array<int,13>&x){
 array<uint16_t,N> own{};array<unsigned char,N> marked{},forbid{};array<uint16_t,10>known{};
 vector<int> ext;int hpos=0;
 for(int i=0;i<13;i++){marked[x[i]]=1;ext.push_back(x[i]);}
 for(int i=0;i<13;i++)for(int j=0;j<i;j++){
  forbid[G.cp(x[i],x[j])]=1;forbid[G.cp(x[i],G.n[x[j]])]=1;
 }
 array<array<int,13>,10> spans;
 for(int b=0;b<10;b++){const auto &B=L.blocks[b];if(B.size()<3)continue;
  const int a=x[B[0]],c=x[B[1]],d=x[B[2]];int seen=0;
  for(int i:{0,a,G.n[a]})for(int j:{0,c,G.n[c]})for(int k:{0,d,G.n[d]}){
   int z=G.p(G.p(i,j),k);if(z&&G.c[z]==z){spans[b][seen++]=z;own[z]|=1u<<b;}
  }
  if(seen!=13)return 0;
  for(int j=0;j<13;j++)if(own[x[j]]&(1u<<b)){
   known[b]++;
   if(j<13&&find(B.begin(),B.end(),j)==B.end())return 0;
  }
  if(known[b]>4)return 0;
 }
 for(int i=0;i<10;i++)if(L.blocks[i].size()>=3){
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
 for(int i=0;i<5;i++)for(int j=0;j<(int)ext.size();j++)if(i!=j){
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

static int maskRank(const array<int,13>&x,int n){
 int m[8][8]={};
 for(int v:x)for(int i=0,a=v;i<n;i++,a/=3)for(int j=0,b=v;j<n;j++,b/=3)m[i][j]+=(a%3)*(b%3);
 int r=0;for(int j=0;j<n;j++){int h=r;while(h<n&&m[h][j]%3==0)h++;if(h==n)continue;
  for(int i=0;i<n;i++)swap(m[r][i],m[h][i]);int a=m[r][j]%3;
  for(int i=r+1;i<n;i++){int b=((3-m[i][j]%3)*a)%3;for(int k=j;k<n;k++)m[i][k]=(m[i][k]+b*m[r][k])%3;}r++;
 }return r;
}
struct Run{const Add&g;ofstream& fp;uint64_t all[9]{},passed[9]{},cov[9]{};
 void process(const Layout&M,int shape,int word,int d,const array<int,13>&x){
  all[d]++;
  if(classify(g,M,x)!=4)return;
  passed[d]++;
  int c=maskRank(x,d);
  if(d<=7&&3<=c&&c<=4){cov[d]++;fp<<shape<<' '<<word<<' '<<d<<' '<<c;for(int a:x)fp<<' '<<a;fp<<'\n';}
  if(d<=6||c>4+2*(d-6)||c<3)return;
  int limit=1;for(int j=0;j<d;j++)limit*=3;
  for(int z=1;z<limit;z++)if(g.c[z]==z){
   int p=1;while(z/p%3==0)p*=3;
   int u=z/p%3==1?g.n[z]:z;array<int,13>y{};bool ok=true;
   for(int i=0;i<13;i++){int q=x[i]/p%3,t=q?g.p(x[i],q==1?u:g.n[u]):x[i];
    t=(t%p)+(t/(3*p))*p;y[i]=g.c[t];if(!y[i]){ok=false;break;}}
   if(ok)process(M,shape,word,d-1,y);
  }
 }
};
int main(int argc,char**argv){if(argc!=4)return 2;Add g;ifstream file(argv[1]),signs(argv[2]);ofstream f(argv[3]);Run run{g,f};
 vector<Layout>L;for(;;){int k;if(!(file>>k))break;Layout M;for(int i=0;i<10;i++){if(i)file>>k;M.blocks[i].resize(k);for(int&x:M.blocks[i])file>>x;}L.push_back(M);}
 int sh,w,d;array<int,13>x;
 while(signs>>sh>>w>>d){for(auto&u:x)signs>>u;run.process(L.at(sh),sh,w,d,x);}
 for(int n=6;n<=8;n++)cout<<n<<' '<<run.all[n]<<' '<<run.passed[n]<<' '<<run.cov[n]<<'\n';}
