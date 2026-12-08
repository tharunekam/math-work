#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int N=328;
using Bits=bitset<N>;
using V=array<int,7>;
int mod(int x){return (x%3+3)%3;}
int encode(V x){int n=0;for(int a:x)n=3*n+mod(a);return n;}
int canon(V x){V y=x;for(int& a:y)a=-a;return min(encode(x),encode(y));}
V dec(int n){V x{};for(int i=6;i>=0;i--){x[i]=n%3;n/=3;}return x;}
Bits pairbad[N],trip[N][N];
int own[2187],chart[N],height[N];
Bits groups[21];int cap[21];vector<int> mem[N];
Bits adj[N];vector<int> chosen;uint64_t nodes,leaves;
int first(Bits b){for(int i=0;i<N;i++)if(b[i])return i;return -1;}
void dfs(Bits P){++nodes;if(chosen.size()==22){++leaves;return;}if(P.count()+chosen.size()<22)return;
 vector<int> order,color;int n=0;Bits R=P;
 while(R.any()){++n;Bits Q=R;while(Q.any()){int v=first(Q);order.push_back(v);color.push_back(n);R.reset(v);Q.reset(v);Q&=~adj[v];}}
 for(int i=int(order.size())-1;i>=0;i--){if(chosen.size()+color[i]<22)return;int v=order[i];P.reset(v);Bits T=P&adj[v];for(int u:chosen)T&=~trip[u][v];bool ok=true;for(int k:mem[v]){if(--cap[k]<0)ok=false;if(cap[k]==0)T&=~groups[k];}if(ok){chosen.push_back(v);dfs(T);chosen.pop_back();}for(int k:mem[v])++cap[k];}
}
int main(int argc,char**argv){int parentid=argc==2?atoi(argv[1]):-1;assert(parentid==3||parentid==4);fill(begin(own),end(own),-1);int ts[4][2]={{0,1},{1,0},{1,1},{1,2}};for(int i=0;i<4;i++)for(int z=0;z<3;z++)for(int k=0;k<27;k++){
 int id=81*i+27*z+k,t=ts[i][0],s=ts[i][1],v=k/9,c=k%9;chart[id]=i;height[id]=z;
 for(int u=0;u<3;u++){int b=u*(u-1)/2;int x=canon({c/3-u*v*s+b*t,c%3+u*v*t+b*s,z,-v*s+u*t,v*t+u*s,t,s});assert(own[x]<0);own[x]=id;}}
 int Q[4]={1,4,10,13};for(int i=0;i<4;i++){assert(own[81*Q[i]]<0);own[81*Q[i]]=324+i;}
 Bits single;vector<int> pts;for(int x=1;x<2187;x++)if(own[x]>=0)pts.push_back(x);
 // Independently enumerate every physical line triple within the orbit universe.
 for(int x:pts)for(int y:pts)if(y<x){V a=dec(x),b=dec(y);for(int s:{-1,1}){V c{};for(int k=0;k<7;k++)c[k]=a[k]+s*b[k];int z=canon(c);if(z==0||own[z]<0)continue;assert(x!=z&&y!=z);int i=own[x],j=own[y],k=own[z];if(i==j&&j==k)single.set(i);else if(i==j||j==k||k==i){if(i==j)j=k;pairbad[i].set(j);pairbad[j].set(i);}else {trip[i][j].set(k);trip[j][i].set(k);trip[i][k].set(j);trip[k][i].set(j);trip[j][k].set(i);trip[k][j].set(i);}}}
 int masks34[2][4]={{2433033,16778368,2687752,67109889},{2756641,33562632,2368530,264320}};const int* masks=masks34[parentid-3];vector<int> parent;for(int i=0;i<4;i++)for(int k=0;k<27;k++)if(masks[i]&(1<<k))parent.push_back(i*81+k);assert(parent.size()==18);
 Bits nonzero;for(int v=0;v<324;v++)if(height[v])nonzero.set(v);
 auto group=[&](int k,Bits m){groups[k]=m;for(int v=0;v<N;v++)if(m[v])mem[v].push_back(k);};
 for(int i=0;i<4;i++){Bits m;for(int v=0;v<324;v++)if(chart[v]==i&&height[v])m.set(v);group(i,m);}
 for(int i=0;i<4;i++)for(int z=1;z<3;z++){Bits m;for(int v=0;v<324;v++)if(chart[v]==i&&height[v]==z)m.set(v);group(4+2*i+z-1,m);}
 for(int x=0;x<3;x++)for(int y=0;y<3;y++){int z[4]={y,x,(x+y)%3,(x+2*y)%3};Bits m;for(int v=0;v<324;v++)if(height[v]&&height[v]==z[chart[v]])m.set(v);group(12+3*x+y,m);}
 uint64_t total=0,solutions=0,rows=0;size_t minC=N,maxC=0;
 for(int a=0;a<18;a++)for(int b=a+1;b<18;b++)for(int c=b+1;c<18;c++)for(int d=c+1;d<18;d++){
  vector<int> base{324,325,326,327};int L[4]={};for(int k=0;k<18;k++)if(k!=a&&k!=b&&k!=c&&k!=d){base.push_back(parent[k]);L[chart[parent[k]]]++;}
  Bits B;for(int v:base)B.set(v);assert((B&single).none());Bits P=nonzero&~single;
  for(int u:base){assert((pairbad[u]&B).none());P&=~pairbad[u];for(int v:base)if(u!=v){assert((trip[u][v]&B).none());P&=~trip[u][v];}}
  for(int v=0;v<324;v++)if(P[v]){adj[v]=P&~pairbad[v];adj[v].reset(v);for(int u:base)adj[v]&=~trip[u][v];}
  for(int i=0;i<4;i++)cap[i]=12-L[i];for(int i=4;i<12;i++)cap[i]=6;
  for(int x=0;x<3;x++)for(int y=0;y<3;y++){int z[4]={y,x,(x+y)%3,(x+2*y)%3};int k=12+3*x+y;cap[k]=14;for(int i=0;i<4;i++)if(z[i]==0)cap[k]-=L[i];if(cap[k]==0)P&=~groups[k];}
  minC=min(minC,P.count());maxC=max(maxC,P.count());nodes=leaves=0;dfs(P);total+=nodes;solutions+=leaves;++rows;if(leaves)cout<<"survivor "<<a<<","<<b<<","<<c<<","<<d<<" "<<leaves<<"\n";
 }
 cout<<"parent "<<parentid<<" rows "<<rows<<" nodes "<<total<<" leaves "<<solutions<<" minC "<<minC<<" maxC "<<maxC<<"\n";assert(rows==3060&&solutions==0);
}
