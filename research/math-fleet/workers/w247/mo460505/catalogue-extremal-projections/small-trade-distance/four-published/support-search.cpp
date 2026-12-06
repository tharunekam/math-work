#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using Row=array<int,6>;
struct Search {
 vector<Row> C; int owner[67][67]{}; vector<int> through[67];
 int M,r,alpha;vector<int> representatives; array<int,143> status{}; array<int,67> deg{},anchor{};
 vector<int> sel; uint64_t nodes=0,starts=0,stops=0,leaves=0; map<int,uint64_t> hist;
 vector<vector<int>> potential; set<vector<int>> uniq;
 Search(vector<Row> d,int maxsize,int minr,vector<int> rr):C(d),M(maxsize),r(minr),representatives(rr) {
  for(int j=0;j<143;j++)for(int x:C[j]){through[x].push_back(j);for(int y:C[j])owner[x][y]=j;}
 }
 void take(int j){status[j]++;sel.push_back(j);for(int x:C[j])deg[x]++;}
 void clear(int j){for(int x:C[j])deg[x]--;sel.pop_back();status[j]--;}
 void dfs(){
  ++nodes;int L=M-int(sel.size()),need=0,needA=0;
  vector<int> weak; for(int x=1;x<=66;x++)if(deg[x]&&deg[x]<r){weak.push_back(x);need+=r-deg[x];if(anchor[x])needA+=r-deg[x];}
  if(!need){
   stops++;auto z=sel;sort(z.begin(),z.end());if(uniq.insert(z).second){potential.push_back(z);hist[z.size()]++;}
   if(!L)return;
   vector<int> ban;
   for(int j=0;j<143;j++)if(!status[j]){
    int fresh=0;for(int x:C[j])fresh+=!deg[x];
    if(fresh*(r-1)>L-1)continue;
    take(j);dfs();clear(j);status[j]++;ban.push_back(j);
   }
   for(int j:ban)status[j]--;return;
  }
  if(!L||need>6*L||(r==3&&needA>3*L))return;
  array<int,143> gain{},ac{};int gc[7]{},sc[7]{};
  for(int x:weak)for(int j:through[x])if(!status[j]){gain[j]++;if(anchor[x])ac[j]++;}
  for(int j=0;j<143;j++)if(!status[j]){gc[gain[j]]++;sc[ac[j]]++;}
  auto top=[](int *f,int l){int s=0;for(int a=6;a>=0&&l;a--){int t=min(f[a],l);s+=t*a;l-=t;}return s;};
  if(top(gc,L)<need||top(sc,L)<needA)return;
  int mg=top(gc,L-1),ma=top(sc,L-1);vector<int> best;size_t bs=200;
  for(int x:weak){vector<int> opts;for(int j:through[x])if(!status[j]&&gain[j]+mg>=need&&ac[j]+ma>=needA)opts.push_back(j);if(int(opts.size())<r-deg[x])return;if(opts.size()<bs){best=opts;bs=opts.size();}}
  for(int j:best){take(j);dfs();clear(j);status[j]++;}for(int j:best)status[j]--;
 }
 void run(){
  for(int a:representatives){alpha=a;for(int j:through[a])status[j]++;
   for(int u=0;u<13;u++)for(int v=0;v<u;v++){
    int h=through[a][u],j=through[a][v];
    if(r==3){for(int w=0;w<v;w++){int k=through[a][w];for(int z:{h,j,k}){take(z);for(int x:C[z])if(x!=a)anchor[x]=1;}starts++;dfs();for(int z:{k,j,h}){clear(z);for(int x:C[z])anchor[x]=0;}}}
    else {
     int X[10],n=0;for(int z:{h,j})for(int x:C[z])if(x!=a)X[n++]=x;
     for(int m=1;m<1024;m+=2)if(__builtin_popcount(unsigned(m))==5&&m!=31){take(h);take(j);
      for(int x=0;x<5;x++)for(int y=5;y<10;y++)if(((m>>x)&1)==((m>>y)&1)){int q=owner[X[x]][X[y]];if(!status[q])take(q);}
      starts++;dfs();while(!sel.empty())clear(sel.back());
     }
    }
   }for(int j:through[a])status[j]--;
  }
 }
};
int main(int argc,char**argv){if(argc!=5)return 1;int which=stoi(argv[4]);int M=stoi(argv[2]),r=stoi(argv[3]);ifstream f(argv[1]);for(int d=0;d<4;d++){vector<Row>C(143);for(auto&z:C)for(int&x:z)f>>x;if(!f)return 2;if(d!=which)continue;Search s(C,M,r,d==3?vector<int>{1,21,41,61,66}:vector<int>{1,2,15,28});s.run();cout<<"DESIGN "<<d+1<<" R "<<r<<" LIMIT "<<M<<" STARTS "<<s.starts<<" NODES "<<s.nodes<<" STOPS "<<s.stops<<" SETS "<<s.potential.size()<<"\n";for(const auto&[k,v]:s.hist)cout<<"SIZE "<<k<<" COUNT "<<v<<"\n";for(const auto&ids:s.potential){cout<<"SUPPORT";for(int j:ids)cout<<" "<<j;cout<<"\n";}cout.flush();}return 0;}
