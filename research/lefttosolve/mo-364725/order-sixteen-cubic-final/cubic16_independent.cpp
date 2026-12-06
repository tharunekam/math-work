#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Mask=__uint128_t;
Mask bit(int i){return Mask(1)<<i;}
int count(Mask x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
int first(Mask x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
vector<int> faces[2];vector<Mask> adj[2];vector<vector<Mask>> triples[2];
struct S{Mask in[2]{},out[2]{},done[2]{};};
uint64_t nodes=0,leaves=0;
void search(S s){++nodes;int side=-1,vertex=-1;vector<Mask> best;
 for(int d=0;d<2;d++)if((s.in[d]&s.out[d])||count(s.in[d])>16)return;
 for(int d=0;d<2;d++)for(Mask m=s.in[d]&~s.done[d];m;m&=m-1){int i=first(m);vector<Mask> options;for(Mask t:triples[d][i])if(!(t&s.out[1-d])&&!(adj[d][i]&s.in[1-d]&~t)&&count(s.in[1-d]|t)<=16)options.push_back(t);if(options.empty())return;if(side<0||options.size()<best.size()){side=d;vertex=i;best=move(options);}}
 if(side<0){if(count(s.in[0])==16&&count(s.in[1])==16){++leaves;for(int d=0;d<2;d++)for(Mask m=s.in[d];m;m&=m-1)assert(count(adj[d][first(m)]&s.in[1-d])==3);}return;}
 s.done[side]|=bit(vertex);for(Mask t:best){S a=s;a.in[1-side]|=t;a.out[1-side]|=adj[side][vertex]^t;search(a);}
}
int main(){for(int x=0;x<256;x++){int k=__builtin_popcount((unsigned)x);if(k==3||k==4)faces[k-3].push_back(x);}for(int d=0;d<2;d++)for(int x:faces[d]){Mask n=0;for(int j=0;j<(int)faces[1-d].size();j++){int y=faces[1-d][j];if(d?(x&y)==y:(x&y)==x)n|=bit(j);}assert(count(n)==5-d);adj[d].push_back(n);vector<Mask> ts;for(Mask t=n;t;t=(t-1)&n)if(count(t)==3)ts.push_back(t);triples[d].push_back(ts);}S s;s.in[0]=1;s.in[1]=triples[0][0][0];s.out[1]=adj[0][0]^s.in[1];s.done[0]=1;search(s);cout<<"nodes="<<nodes<<" leaves="<<leaves<<"\n";}
