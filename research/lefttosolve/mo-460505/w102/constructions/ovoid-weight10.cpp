#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using P=array<int,4>;
vector<P> V;
P add(P x,P y,int k){for(int i=0;i<4;i++)x[i]=(x[i]+k*y[i]+3)%3;return x;}
int id(P x){return ((x[0]*3+x[1])*3+x[2])*3+x[3];}
int dot(P x,P y){int a=0;for(int i=0;i<4;i++)a+=x[i]*y[i];return a%3;}
P O[10]={{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1},{0,1,1,1},{1,0,1,1},{1,1,0,2},{1,1,2,0},{1,2,1,2},{1,2,2,1}};
int norm(P x){return min(id(x),id(add(P{},x,2)));}
bool shortdir(P x){for(P s:O)if(norm(x)==norm(s))return true;return false;}
bitset<81> adj[81];int third[81][81],bins[10][81],mass[10][3];vector<int> selected;long long hist[11][31],countk[11];
void adjust(int x,int d){for(int i=0;i<10;i++)mass[i][bins[i][x]]+=d;}
void record(){int t=0;for(auto m:mass)t+=min({m[0],m[1],m[2]});hist[selected.size()][t]++;}
void dfs(bitset<81> todo){int k=selected.size();if(k>=8)countk[k]++;if(k==10){record();return;}if(k==9)for(int x:selected){adjust(x,1);record();adjust(x,-1);}if(k==8)for(int i=0;i<k;i++){adjust(selected[i],1);for(int j=i;j<k;j++){adjust(selected[j],1);record();adjust(selected[j],-1);}adjust(selected[i],-1);}if(k+(int)todo.count()<8)return;for(int x=1;x<81;x++)if(todo[x]){todo.reset(x);auto next=todo&adj[x];for(int y:selected)next.reset(third[x][y]);selected.push_back(x);adjust(x,1);dfs(next);adjust(x,-1);selected.pop_back();}}
int main(){for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)V.push_back({a,b,c,d});int n=0;for(P x:V)if(id(x)&&id(x)==norm(x)){int k=0;for(P s:O)k+=dot(x,s)==0;if(k==1){for(int j=0;j<81;j++)bins[n][j]=dot(x,V[j]);n++;}}assert(n==10);for(int x=0;x<81;x++)for(int y=0;y<81;y++){if(x!=y&&!shortdir(add(V[x],V[y],2)))adj[x].set(y);third[x][y]=id(add(P{},add(V[x],V[y],1),2));}selected={0};adjust(0,1);dfs(adj[0]);for(int k=8;k<=10;k++){cout<<k<<" support "<<countk[k]<<" hist";for(int t=0;t<=30;t++)if(hist[k][t])cout<<" "<<t<<":"<<hist[k][t];cout<<"\n";}}
