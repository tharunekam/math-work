#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>
using namespace std;using U=uint64_t;using Big=unsigned __int128;
int count(Big b){return popcount(U(b))+popcount(U(b>>64));}
int low(Big b){return U(b)?countr_zero(U(b)):64+countr_zero(U(b>>64));}
struct Search{
 int p,delta;vector<array<int,2>> P;vector<vector<int>> norm;vector<vector<vector<int>>> bins;vector<int> V,Q;array<Big,80>nb{};set<string>seen[11];long long palettes=0,hits[11]{};
 Search(int prime):p(prime),P(p*p),norm(p*p,vector<int>(p*p)),bins(p,vector<vector<int>>(p)) {for(int i=0;i<p*p;i++)P[i]={i/p,i%p};}
 void build(int c){delta=c;for(auto&d:bins)for(auto&f:d)f.clear();for(int i=0;i<p*p;i++)for(int j=0;j<i;j++){int x=P[i][0]-P[j][0],y=P[i][1]-P[j][1];norm[i][j]=norm[j][i]=(x*x+c*y*y)%p;}for(int i=0;i<p*p;i++)if(norm[i][0]&&norm[i][p])bins[norm[i][0]][norm[i][p]].push_back(i);}
 void record(){int n=Q.size();hits[n]++;string w;array<int,64> rel{};int fresh=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){int c=norm[Q[i]][Q[j]];if(!rel[c])rel[c]=++fresh;w+=char('0'+rel[c]-1);}if(seen[n].insert(w).second)cout<<n<<' '<<w<<' '<<delta<<' '<<p<<'\n';}
 void dfs(Big avail){int n=Q.size();if(n>=8)record();if(n==10)return;while(avail){if(n+count(avail)<8)return;int i=low(avail);avail&=avail-1;Q.push_back(V[i]);dfs(avail&nb[i]);Q.pop_back();}}
 void run(U colors,const vector<int>& A){palettes++;V.clear();for(int a:A)for(int b:A)for(int q:bins[a][b])V.push_back(q);int n=V.size();if(n>79)throw 1;for(int i=0;i<n;i++){nb[i]=0;for(int j=i+1;j<n;j++)if(colors>>norm[V[i]][V[j]]&1)nb[i]|=Big(1)<<j;}Q={0,p};dfs((Big(1)<<n)-1);}
 void choose(int next,U colors,vector<int>& A){if(A.size()==6){run(colors,A);return;}for(int i=next;i<=p-6+(int)A.size();i++){A.push_back(i);choose(i+1,colors|(U(1)<<i),A);A.pop_back();}}
 void all(){set<int>sqrt;for(int x=1;x<p;x++)sqrt.insert(x*x%p);int d=2;while(sqrt.count(d))d++;for(int f:{1,d}){build(f);vector<int>a={1};choose(2,2,a);}cerr<<"p="<<p<<" nonsquare="<<d<<" palettes="<<palettes;for(int n=8;n<=10;n++)cerr<<" n"<<n<<"_occurrences="<<hits[n]<<" ordered_matrix_words="<<seen[n].size();cerr<<'\n';}
};
int main(int argc,char**argv){if(argc!=2)return 1;int p=stoi(argv[1]);if(p<13||p>61)return 2;Search(p).all();}
