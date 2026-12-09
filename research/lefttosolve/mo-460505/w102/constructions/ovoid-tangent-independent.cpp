// Exact physical-coordinate replay of the tangent-marginal bound.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <vector>
using namespace std;
using Point=array<int,4>;
vector<Point> V;
Point plusP(Point x,Point y){for(int i=0;i<4;i++)x[i]=(x[i]+y[i])%3;return x;}
Point minusP(Point x,Point y){for(int i=0;i<4;i++)x[i]=(x[i]+3-y[i])%3;return x;}
int dotP(Point x,Point y){int a=0;for(int i=0;i<4;i++)a+=x[i]*y[i];return a%3;}
Point O[10]={{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1},{0,1,1,1},{1,0,1,1},{1,1,0,2},{1,1,2,0},{1,2,1,2},{1,2,2,1}};
int id(Point x){return ((x[0]*3+x[1])*3+x[2])*3+x[3];}
int sign_id(Point x){return min(id(x),id(minusP(Point{},x)));}
bool shortDir(Point x){for(auto s:O)if(sign_id(x)==sign_id(s))return true;return false;}
vector<Point> tangent;
bitset<81> adj[81];int third[81][81], bin[10][81];
long long cnt[10],hist[10][10][31];int mass[10][3];vector<int> selected;
void adjust(int x,int d){for(int i=0;i<10;i++)mass[i][bin[i][x]]+=d;}
void count_hist(int w){int score=0;for(auto m:mass)score+=min({m[0],m[1],m[2]});hist[w][selected.size()][score]++;}
void dfs(bitset<81> todo){int k=selected.size();if(k>=2){cnt[k]++;count_hist(k);if(k<=8)for(int x:selected){adjust(x,1);count_hist(k+1);adjust(x,-1);}if(k<=7)for(int i=0;i<k;i++){adjust(selected[i],1);for(int j=i;j<k;j++){adjust(selected[j],1);count_hist(k+2);adjust(selected[j],-1);}adjust(selected[i],-1);}}
 if(k==9)return;
 for(int x=1;x<81;x++)if(todo[x]){todo.reset(x);auto next=todo&adj[x];for(int y:selected)next.reset(third[x][y]);selected.push_back(x);adjust(x,1);dfs(next);adjust(x,-1);selected.pop_back();}}
int main(){for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)for(int d=0;d<3;d++)V.push_back({a,b,c,d});for(auto x:V)if(id(x)&&id(x)==sign_id(x)){int n=0;for(auto s:O)n+=(dotP(x,s)==0);if(n==1)tangent.push_back(x);}assert(tangent.size()==10);
 for(int x=0;x<81;x++)for(int y=0;y<81;y++){if(x!=y&&!shortDir(minusP(V[x],V[y])))adj[x].set(y);third[x][y]=id(minusP(Point{},plusP(V[x],V[y])));}for(int i=0;i<10;i++)for(int x=0;x<81;x++)bin[i][x]=dotP(tangent[i],V[x]);
 selected={0};adjust(0,1);dfs(adj[0]);int expected[10]={0,0,0,2,4,6,9,10,12,13};for(int k=2;k<=9;k++){assert(cnt[k]*(k-1)%60==0);cout<<"support "<<k<<" fixed-zero "<<cnt[k]<<" normalized-pair "<<cnt[k]*(k-1)/60<<"\n";}for(int w=2;w<=9;w++){int biggest=0;for(int k=max(2,w-2);k<=w;k++){int maxscore=0;cout<<"weight "<<w<<" support "<<k<<" hist";for(int m=0;m<=30;m++)if(hist[w][k][m]){assert(hist[w][k][m]*(k-1)%60==0);cout<<" "<<m<<":"<<hist[w][k][m]*(k-1)/60;maxscore=m;}cout<<" max "<<maxscore<<"\n";biggest=max(biggest,maxscore);}assert(biggest==expected[w]);}cout<<"all maxima confirmed\n";}
