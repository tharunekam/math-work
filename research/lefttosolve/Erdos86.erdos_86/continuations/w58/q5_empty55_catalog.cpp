// Enumerate the prescribed-empty 55-edge Q5 family via Q2 x Q3.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
using Mask = unsigned;
using namespace std;
int edge3[8][3], edge5[32][5];
array<array<int,2>,4> base_edges={{{0,1},{2,3},{0,2},{1,3}}};
vector<Mask> cat[10];
array<Mask,4> outer;
array<int,7> seq={7,3,5,6,1,2,4};
array<Mask,8> holes;
struct Arc {int u,v;Mask conflict;};
array<Arc,9> arcs;
long long tuplenum[3]{},sols[3]{};
int extra;
void write_solution() {
  array<Mask,5> graph{};
  for(int y=0;y<8;y++) {
    if(y)for(int b=0;b<4;b++)if(!(holes[y]>>b&1)) {
      int u=base_edges[b][0]+4*y, i=b/2;
      graph[i] |= 1u<<edge5[u][i];
    }
    for(int j=0;j<3;j++)if(!(y>>j&1))for(int x=0;x<4;x++)if(outer[x]>>edge3[y][j]&1)
      graph[j+2] |= 1u<<edge5[x+4*y][j+2];
  }
  sols[extra]++;
  for (int i=4;i>=0;--i) {
    static const char digits[]="0123456789abcdef";
    for(int j=3;j>=0;--j)cout<<digits[(graph[i]>>(4*j))&15];
  }
  cout<<'\n';
}
void try_layers(int pos,int left) {
  if(pos==7){if(left==0)write_solution();return;}
  int y=seq[pos];Mask need=0;
  for(const auto&a:arcs){
    if(a.v==y&&holes[a.u]) need |= a.conflict & ~holes[a.u];
    if(a.u==y&&holes[a.v]) need |= a.conflict & ~holes[a.v];
  }
  for(Mask h=1;h<16;h++) {
    int used=popcount(h)-1;
    if(used>left||(need&~h))continue;
    if(pos==6&&used!=left)continue;
    holes[y]=h;try_layers(pos+1,left-used);
  }
  holes[y]=0;
}
void gen_outer(int p,int budget) {
  if(p<4){for(int miss=0;miss<=budget;miss++)for(Mask h:cat[9-miss]){
    outer[p]=h;gen_outer(p+1,budget-miss);}
    return;}
  extra=budget; // unused outer deficit becomes the horizontal deficit.
  tuplenum[extra]++;
  int a=0;
  for(int y=1;y<8;y++)for(int j=0;j<3;j++)if(!(y>>j&1)) {
    int k=edge3[y][j];Mask conflicts=0;
    for(int b=0;b<4;b++)if(((outer[base_edges[b][0]]&outer[base_edges[b][1]])>>k)&1)
      conflicts |= 1u<<b;
    if(popcount(conflicts)>2+extra)return;
    arcs[a++]={y,y^(1<<j),conflicts};
  }
  try_layers(0,extra);
}
int main() {
  int k=0;
  for(int i=0;i<3;i++)for(int u=0;u<8;u++)if(!(u>>i&1))edge3[u][i]=k++;
  for(int i=0;i<5;i++){int l=0;for(int u=0;u<32;u++)if(!(u>>i&1))edge5[u][i]=l++;}
  vector<Mask> fs;
  for(int i=0;i<3;i++)for(int j=i+1;j<3;j++)for(int u=0;u<8;u++)if(!(u&((1<<i)|(1<<j))))
    fs.push_back((1u<<edge3[u][i])|(1u<<edge3[u^(1<<j)][i])|
                 (1u<<edge3[u][j])|(1u<<edge3[u^(1<<i)][j]));
  for(Mask h=0;h<4096;h++){int s=popcount(h);if(s<7||s>9)continue;
    bool ok=true;for(Mask f:fs)if((h&f)==f)ok=false;if(ok)cat[s].push_back(h);}
  gen_outer(0,2);
  for(int r=0;r<=2;r++)cerr<<"horizontal deficit "<<r<<" outer tuples "<<tuplenum[r]<<" solutions "<<sols[r]<<'\n';
}
