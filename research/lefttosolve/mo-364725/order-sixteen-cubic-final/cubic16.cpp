#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
#include <algorithm>
#include <map>
using namespace std;
using M=__uint128_t;
int pc(M x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
M bit(int i){return M(1)<<i;}
int first(M x){return (uint64_t)x?__builtin_ctzll((uint64_t)x):64+__builtin_ctzll((uint64_t)(x>>64));}
vector<int> labels[2];vector<M> nb[2];
struct State{M yes[2]{},no[2]{};};
uint64_t nodes=0,leaves=0,nonsingular=0;map<long long,uint64_t> dets;
long long det(State const& s){long long A[16][16]={};int i=0;for(M r=s.yes[0];r;r&=r-1,++i){int a=labels[0][first(r)],j=0;for(M c=s.yes[1];c;c&=c-1,++j){int b=labels[1][first(c)];if((a&b)==a){int d=b^a;A[i][j]=__builtin_popcount(b&(d-1))%2?-1:1;}}}long long p=1,sign=1;for(int k=0;k<15;k++){int t=k;while(t<16&&!A[t][k])t++;if(t==16)return 0;if(t!=k){for(int j=0;j<16;j++)swap(A[t][j],A[k][j]);sign=-sign;}long long q=A[k][k];for(int i=k+1;i<16;i++){for(int j=k+1;j<16;j++){long long n=A[i][j]*q-A[i][k]*A[k][j];assert(n%p==0);A[i][j]=n/p;}A[i][k]=0;}p=q;}return sign*A[15][15];}
void go(State s){++nodes;int bs=-1,need=0,score=100;M opt=0;
 while(true){State old=s;bs=-1;score=100;for(int d=0;d<2;d++){if((s.yes[d]&s.no[d])||pc(s.yes[d])>16)return;if(pc(s.yes[d])==16)s.no[d]|=((bit(labels[d].size())-1)^s.yes[d]);for(M a=s.yes[d];a;a&=a-1){M n=nb[d][first(a)];int h=pc(n&s.yes[1-d]);M u=n&~(s.yes[1-d]|s.no[1-d]);int m=pc(u),k=3-h;if(k<0||k>m)return;if(k==0)s.no[1-d]|=u;else if(k==m)s.yes[1-d]|=u;else {int ways=m==4&&k==2?6:m==5&&(k==2||k==3)?10:m;if(ways<score){score=ways;bs=1-d;opt=u;need=k;}}}}
 if(s.yes[0]==old.yes[0]&&s.yes[1]==old.yes[1]&&s.no[0]==old.no[0]&&s.no[1]==old.no[1])break;}
 if(bs<0){if(pc(s.yes[0])!=16||pc(s.yes[1])!=16)return;for(int d=0;d<2;d++)for(M a=s.yes[d];a;a&=a-1)assert(pc(nb[d][first(a)]&s.yes[1-d])==3);++leaves;auto z=det(s);dets[abs(z)]++;if(z){nonsingular++;if(nonsingular==1){cerr<<"witness\n";for(int d=0;d<2;d++){for(M a=s.yes[d];a;a&=a-1)cerr<<labels[d][first(a)]<<",";cerr<<"\n";}}}return;}
 for(M a=opt;;a=(a-1)&opt){if(pc(a)==need){State t=s;t.yes[bs]|=a;t.no[bs]|=opt^a;go(t);}if(!a)break;}
}
int main(){for(int i=0;i<256;i++){int k=__builtin_popcount((unsigned)i);if(k==3||k==4)labels[k-3].push_back(i);}for(int d=0;d<2;d++){for(int a:labels[d]){M n=0;for(int j=0;j<(int)labels[1-d].size();j++){int b=labels[1-d][j];if(d?(a&b)==b:(a&b)==a)n|=bit(j);}assert(pc(n)==5-d);nb[d].push_back(n);}}State s;s.yes[0]=1;M n=nb[0][0];for(int i=0;i<3;i++){M b=n&-n;s.yes[1]|=b;n^=b;}s.no[1]=n;go(s);cout<<"nodes="<<nodes<<" leaves="<<leaves<<" nonsingular="<<nonsingular<<"\n";for(auto [d,c]:dets)cout<<"absdet="<<d<<" count="<<c<<"\n";}
