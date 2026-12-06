#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>
using namespace std;
using M=__uint128_t;
M bit(int i){return M(1)<<i;}
int pc(M x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int first(M x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
vector<int> faces[2];vector<M> adj[2];vector<vector<M>> triples[2];
struct S{M in[2]{},out[2]{},done[2]{};};
uint64_t nodes,leaves;map<long long,uint64_t> dets;
long long determinant(const S& s){long long A[17][17]={};int i=0;for(M r=s.in[0];r;r&=r-1,++i){int a=faces[0][first(r)],j=0;for(M c=s.in[1];c;c&=c-1,++j){int b=faces[1][first(c)];if((a&b)==a){int d=b^a;A[i][j]=__builtin_popcount((unsigned)(b&(d-1)))%2?-1:1;}}}long long p=1,sign=1;for(int k=0;k<16;k++){int t=k;while(t<17&&!A[t][k])++t;if(t==17)return 0;if(t!=k){for(int j=0;j<17;j++)swap(A[t][j],A[k][j]);sign=-sign;}long long q=A[k][k];for(int i=k+1;i<17;i++){for(int j=k+1;j<17;j++){long long n=A[i][j]*q-A[i][k]*A[k][j];assert(n%p==0);A[i][j]=n/p;}A[i][k]=0;}p=q;}return sign*A[16][16];}
void search(S s){++nodes;int side=-1,vertex=-1;vector<M> best;
 for(int d=0;d<2;d++)if((s.in[d]&s.out[d])||pc(s.in[d])>17)return;
 for(int d=0;d<2;d++)for(M m=s.in[d]&~s.done[d];m;m&=m-1){int i=first(m);vector<M> options;for(M t:triples[d][i])if(!(t&s.out[1-d])&&!(adj[d][i]&s.in[1-d]&~t)&&pc(s.in[1-d]|t)<=17)options.push_back(t);if(options.empty())return;if(side<0||options.size()<best.size()){side=d;vertex=i;best=move(options);}}
 if(side<0){if(pc(s.in[0])==17&&pc(s.in[1])==17){++leaves;for(int d=0;d<2;d++)for(M m=s.in[d];m;m&=m-1)assert(pc(adj[d][first(m)]&s.in[1-d])==3);auto z=determinant(s);dets[abs(z)]++;if(z){cerr<<"witness determinant="<<z<<"\n";for(int d=0;d<2;d++){for(M m=s.in[d];m;m&=m-1)cerr<<faces[d][first(m)]<<",";cerr<<"\n";}}}return;}
 s.done[side]|=bit(vertex);for(M t:best){S a=s;a.in[1-side]|=t;a.out[1-side]|=adj[side][vertex]^t;search(a);}}
void run(int n){for(int d=0;d<2;d++){faces[d].clear();adj[d].clear();triples[d].clear();}nodes=leaves=0;dets.clear();for(int x=0;x<(1<<n);x++){int k=__builtin_popcount((unsigned)x);if(k==3||k==4)faces[k-3].push_back(x);}for(int d=0;d<2;d++)for(int x:faces[d]){M m=0;for(int j=0;j<(int)faces[1-d].size();j++){int y=faces[1-d][j];if(d?(x&y)==y:(x&y)==x)m|=bit(j);}assert(pc(m)==(d?4:n-3));adj[d].push_back(m);vector<M> ts;for(M t=m;t;t=(t-1)&m)if(pc(t)==3)ts.push_back(t);triples[d].push_back(ts);}S s;s.in[0]=1;s.in[1]=triples[0][0][0];s.out[1]=adj[0][0]^s.in[1];s.done[0]=1;search(s);cout<<"n="<<n<<" nodes="<<nodes<<" leaves="<<leaves<<"\n";for(auto [d,c]:dets)cout<<"absdet="<<d<<" count="<<c<<"\n";}
int main(){run(7);run(8);}
