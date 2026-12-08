#include <algorithm>
#include <array>
#include <cstdlib>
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
Bits adj[N],cut[2];vector<int> chosen;uint64_t nodes,leaves,cutnodes;int ncuts,used[2];
int first(Bits b){for(int i=N-1;i>=0;i--)if(b[i])return i;return -1;}
void dfs(Bits P){++nodes;for(int k=0;k<ncuts;k++)if(!used[k]&&(P&cut[k]).none()){++cutnodes;return;}if(chosen.size()==22){++leaves;return;}if(P.count()+chosen.size()<22)return;
 vector<int> order,color;int n=0;Bits R=P;
 while(R.any()){++n;Bits Q=R;while(Q.any()){int v=first(Q);order.push_back(v);color.push_back(n);R.reset(v);Q.reset(v);Q&=~adj[v];}}
 for(int i=int(order.size())-1;i>=0;i--){if(chosen.size()+color[i]<22)return;int v=order[i];P.reset(v);Bits T=P&adj[v];for(int u:chosen)T&=~trip[u][v];bool ok=true;for(int k:mem[v]){if(--cap[k]<0)ok=false;if(cap[k]==0)T&=~groups[k];}if(ok){chosen.push_back(v);for(int k=0;k<ncuts;k++)used[k]+=cut[k][v];dfs(T);for(int k=0;k<ncuts;k++)used[k]-=cut[k][v];chosen.pop_back();}for(int k:mem[v])++cap[k];}
}
int main(int argc,char**argv){int parentid=argc>=2?atoi(argv[1]):-1;assert(parentid>=0&&parentid<6);int beginrow=argc>=3?atoi(argv[2]):0,endrow=argc>=4?atoi(argv[3]):3060;assert(0<=beginrow&&beginrow<endrow&&endrow<=3060);fill(begin(own),end(own),-1);int ts[4][2]={{0,1},{1,0},{1,1},{1,2}};for(int i=0;i<4;i++)for(int z=0;z<3;z++)for(int k=0;k<27;k++){
 int id=81*i+27*z+k,t=ts[i][0],s=ts[i][1],v=k/9,c=k%9;chart[id]=i;height[id]=z;
 V x={c/3,c%3,z,-v*s,v*t,t,s};for(int u=0;u<3;u++){int y=canon(x);assert(own[y]<0);own[y]=id;x[0]+=x[3];x[1]+=x[4];x[3]+=x[5];x[4]+=x[6];}}
 int Qs[6][4]={{1,3,9,13},{1,3,10,14},{1,4,10,13},{1,4,10,13},{1,4,10,13},{1,4,10,13}};const int* Q=Qs[parentid];for(int i=0;i<4;i++){assert(own[81*Q[i]]<0);own[81*Q[i]]=324+i;}
 Bits single;vector<int> pts;for(int x=1;x<2187;x++)if(canon(dec(x))==x)pts.push_back(x);assert(pts.size()==1093);
 // Enumerate each complete projective line once, including ineligible points.
 uint64_t lines=0;for(int x:pts)for(int y:pts)if(y>x){V a=dec(x),b=dec(y),c{},d{};for(int k=0;k<7;k++){c[k]=a[k]+b[k];d[k]=a[k]-b[k];}int z=canon(c),w=canon(d);if(z<y||w<y)continue;lines++;int L[4]={x,y,z,w};for(int omit=0;omit<4;omit++){int ids[3],n=0;for(int i=0;i<4;i++)if(i!=omit)ids[n++]=own[L[i]];sort(ids,ids+3);int i=ids[0],j=ids[1],k=ids[2];if(i<0)continue;if(i==k)single.set(i);else if(i==j||j==k){pairbad[i].set(k);pairbad[k].set(i);}else{trip[i][j].set(k);trip[j][i].set(k);trip[i][k].set(j);trip[k][i].set(j);trip[j][k].set(i);trip[k][j].set(i);}}}assert(lines==99463);
 int masksAll[6][4]={{3154449,2753569,67117312,16781440},{3154449,2753569,67117312,16781440},{3154449,2753569,67117312,16781440},{2433033,16778368,2687752,67109889},{2756641,33562632,2368530,264320},{4210720,8389136,950275,2392594}};const int* masks=masksAll[parentid];vector<int> parent;for(int i=0;i<4;i++)for(int k=0;k<27;k++)if(masks[i]&(1<<k))parent.push_back(i*81+k);assert(parent.size()==18);
 Bits nonzero;for(int v=0;v<324;v++)if(height[v])nonzero.set(v);
 auto group=[&](int k,Bits m){groups[k]=m;for(int v=0;v<N;v++)if(m[v])mem[v].push_back(k);};
 for(int i=0;i<4;i++){Bits m;for(int v=0;v<324;v++)if(chart[v]==i&&height[v])m.set(v);group(i,m);}
 for(int i=0;i<4;i++)for(int z=1;z<3;z++){Bits m;for(int v=0;v<324;v++)if(chart[v]==i&&height[v]==z)m.set(v);group(4+2*i+z-1,m);}
 for(int x=0;x<3;x++)for(int y=0;y<3;y++){int z[4]={y,x,(x+y)%3,(x+2*y)%3};Bits m;for(int v=0;v<324;v++)if(height[v]&&height[v]==z[chart[v]])m.set(v);group(12+3*x+y,m);}
 // Exact dual incidence cuts from NO-SATURATED-SECTION.md, with all multiplicities retained.
 int ns0[]={4,5,250,274,297,895,904,910,1137,1139,1150,1151,1155,1157,1379,1385,1390,1393,1399,1402};
 int ns1[]={4,5,250,274,297,814,823,829,1056,1058,1069,1070,1074,1076,1298,1304,1309,1312,1318,1321};
 int ns5[]={1,3,326,327,351,359,382,386,811,813,820,822,828,835,1142,1144,1160,1221,1229,1238};
 ncuts=parentid==0?2:(parentid==1||parentid==5?1:0);assert(24*168>108*33);
 const int* ns=parentid==1?ns1:parentid==5?ns5:ns0;
 for(int k=0;k<ncuts;k++)for(int p:pts)if(own[p]>=0){V x=dec(p);if(k){x[0]+=2*x[2];x[1]+=2*x[2];x[2]*=2;}int coeff=0;for(int r=0;r<3;r++){for(int j=0;j<20;j++){V f=dec(ns[j]);int v=0;for(int l=0;l<7;l++)v+=f[l]*x[l];if(mod(v)==0)coeff+=j<2?1:3;}x[0]+=x[3];x[1]+=x[4];x[3]+=x[5];x[4]+=x[6];}if(coeff>33)cut[k].set(own[p]);}
 uint64_t total=0,solutions=0,rows=0,totalcut=0,index=0;size_t minC=N,maxC=0;
 for(int a=0;a<18;a++)for(int b=a+1;b<18;b++)for(int c=b+1;c<18;c++)for(int d=c+1;d<18;d++){
  int row=index++;if(row<beginrow||row>=endrow)continue;vector<int> base{324,325,326,327};int L[4]={};for(int k=0;k<18;k++)if(k!=a&&k!=b&&k!=c&&k!=d){base.push_back(parent[k]);L[chart[parent[k]]]++;}
  Bits B;for(int v:base)B.set(v);for(int k=0;k<ncuts;k++){assert((B&cut[k]).none());assert(used[k]==0);}assert((B&single).none());Bits P=nonzero&~single;
  for(int u:base){assert((pairbad[u]&B).none());P&=~pairbad[u];for(int v:base)if(u!=v){assert((trip[u][v]&B).none());P&=~trip[u][v];}}
  for(int v=0;v<324;v++)if(P[v]){adj[v]=P&~pairbad[v];adj[v].reset(v);for(int u:base)adj[v]&=~trip[u][v];}
  for(int i=0;i<4;i++)cap[i]=12-L[i];for(int i=4;i<12;i++)cap[i]=6;
  for(int x=0;x<3;x++)for(int y=0;y<3;y++){int z[4]={y,x,(x+y)%3,(x+2*y)%3};int k=12+3*x+y;cap[k]=14;for(int i=0;i<4;i++)if(z[i]==0)cap[k]-=L[i];if(cap[k]==0)P&=~groups[k];}
  minC=min(minC,P.count());maxC=max(maxC,P.count());nodes=leaves=cutnodes=0;dfs(P);total+=nodes;totalcut+=cutnodes;solutions+=leaves;++rows;if(leaves)cout<<"survivor "<<a<<","<<b<<","<<c<<","<<d<<" "<<leaves<<"\n";
 }
 cout<<"parent "<<parentid<<" interval "<<beginrow<<" "<<endrow<<" rows "<<rows<<" nodes "<<total<<" cutnodes "<<totalcut<<" leaves "<<solutions<<" minC "<<minC<<" maxC "<<maxC<<"\n";assert(index==3060&&rows==endrow-beginrow&&solutions==0);
}
