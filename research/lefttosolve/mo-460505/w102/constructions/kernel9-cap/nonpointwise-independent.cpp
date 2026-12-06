#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using M=uint64_t;
const int N=19683,P[9]={1,3,9,27,81,243,729,2187,6561};
// Work directly in the ideal ann(I) of the full nine-dimensional ring,
// rather than transposing matrices on the quotient A/I.
int add(int a,int b){int c=0;for(int i=0;i<9;i++,a/=3,b/=3)c+=P[i]*((a%3+b%3)%3);return c;}
int minusv(int a){int c=0;for(int i=0;i<9;i++,a/=3)c+=P[i]*((3-a%3)%3);return c;}
int canon(int a){return min(a,minusv(a));}
int multx(int p){int out=0;for(int i=0;i<2;i++)for(int j=0;j<3;j++)out+=P[3*(i+1)+j]*(p/P[3*i+j]%3);return out;}
int multy(int p){int out=0;for(int i=0;i<3;i++)for(int j=0;j<2;j++)out+=P[3*i+j+1]*(p/P[3*i+j]%3);return out;}
int act(int v,int i,int j){for(int a=0;a<i;a++)v=add(v,multx(v));for(int b=0;b<j;b++)v=add(v,multy(v));return canon(v);}
M pairban[63], tripleban[63][63];
uint64_t nodes;int best;vector<int> witness;
void dfs(M rem,vector<int>&chosen){nodes++;if((int)chosen.size()>best){best=chosen.size();witness=chosen;}while((int)chosen.size()+__builtin_popcountll(rem)>best){int i=__builtin_ctzll(rem);rem&=rem-1;M next=rem&~pairban[i];for(int j:chosen)next&=~tripleban[i][j];chosen.push_back(i);dfs(next,chosen);chosen.pop_back();}}
int main(){for(auto [a,b]:vector<pair<int,int>>{{1,0},{0,1},{1,1},{1,2}}){vector<int>pts;for(int v=1;v<N;v++)if(v%3==0&&(b*(v/P[3]%3)+a*(v/P[1]%3))%3==0&&canon(v)==v)pts.push_back(v);assert(pts.size()==1093);
 int label[N];fill(label,label+N,-1);vector<vector<int>>orbits;int sizes[10]={};for(int p:pts)if(label[p]==-1){set<int>o;for(int i=0;i<3;i++)for(int j=0;j<3;j++)o.insert(act(p,i,j));sizes[o.size()]++;for(int x:o){assert(label[x]==-1);label[x]=orbits.size();}orbits.emplace_back(o.begin(),o.end());}assert(sizes[1]==1&&sizes[3]==16&&sizes[9]==116);
 // Independently enumerate each projective line once, by its smallest two points.
 static bool bad[133][133][133];fill(&bad[0][0][0],&bad[0][0][0]+133*133*133,false);int lines=0;for(int p:pts)for(int q:pts)if(p<q){int r=canon(add(p,q)),s=canon(add(p,minusv(q)));if(r<q||s<q)continue;lines++;array<int,4>l={label[p],label[q],label[r],label[s]};for(int k=0;k<4;k++){array<int,3>t;int j=0;for(int i=0;i<4;i++)if(i!=k)t[j++]=l[i];sort(t.begin(),t.end());do{bad[t[0]][t[1]][t[2]]=true;}while(next_permutation(t.begin(),t.end()));}}assert(lines==99463);
 vector<int>F;for(int i=0;i<(int)orbits.size();i++)if(orbits[i].size()==9&&!bad[i][i][i])F.push_back(i);assert(F.size()==63);fill(pairban,pairban+63,0);fill(&tripleban[0][0],&tripleban[0][0]+63*63,0);int np=0,nt=0;for(int i=0;i<63;i++)for(int j=i+1;j<63;j++){int x=F[i],y=F[j];if(bad[x][x][y]||bad[x][y][y]){pairban[i]|=1ull<<j;pairban[j]|=1ull<<i;np++;}for(int k=j+1;k<63;k++)if(bad[x][y][F[k]]){tripleban[i][j]|=1ull<<k;tripleban[i][k]|=1ull<<j;tripleban[j][k]|=1ull<<i;tripleban[j][i]|=1ull<<k;tripleban[k][i]|=1ull<<j;tripleban[k][j]|=1ull<<i;nt++;}}
 nodes=0;best=0;witness.clear();vector<int>ch;dfs((1ull<<63)-1,ch);assert(best<11);set<int>S;for(int i:witness)for(int p:orbits[F[i]])S.insert(p);assert(S.size()==9*best);for(int p:S)for(int q:S)if(p<q){assert(!S.count(canon(add(p,q))));assert(!S.count(canon(add(p,minusv(q)))));}
 cout<<"I "<<a<<","<<b<<" points "<<pts.size()<<" lines "<<lines<<" admissible free "<<F.size()<<" pairs "<<np<<" triples "<<nt<<" maximum "<<best<<" nodes "<<nodes<<" expanded witness "<<S.size()<<endl;
 }}
