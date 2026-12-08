#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr int q=81,N=q*q;
using Mask=__uint128_t; using U=__uint128_t;
int M[q][q],S[q][q],F[4][q],I[q],ns;
int enc(int *v){int r=0;for(int i=3;i>=0;i--)r=3*r+(v[i]%3+3)%3;return r;}
int mul(int a,int b){int u[4],v[4],w[7]={};for(int i=0;i<4;i++){u[i]=a%3;v[i]=b%3;a/=3;b/=3;}for(int i=0;i<4;i++)for(int j=0;j<4;j++)w[i+j]+=u[i]*v[j];for(int i=6;i>=4;i--){w[i-4]+=w[i];w[i-3]-=w[i];}return enc(w);}
int sub(int a,int b){int v[4];for(int i=0;i<4;i++){v[i]=a%3-b%3;a/=3;b/=3;}return enc(v);}
Mask bit(int d){assert(d>0&&d<q);return Mask(1)<<(d-1);}
int norm(int form,int x,int y){return form?S[M[x][x]][M[ns][M[y][y]]]:M[x][y];}
int dist(int form,int a,int b){return norm(form,S[a/q][b/q],S[a%q][b%q]);}
vector<int> cell[2][q][q];
long long reps,weight,normalized,nodes[2],large[2],maxcap[2];
int k;vector<int> P{1};
U adj[128];
int count(U x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}
int first(U x){return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));}
// Proper greedy coloring bounds clique number: each color is independent.
int color(U rem){int c=0;while(rem){++c;U a=rem;while(a){int v=first(a);U b=U(1)<<v;rem&=~b;a&=~(b|adj[v]);}}return c;}
bool search(U rem,int need,int form){++nodes[form];if(need==0)return true;if(count(rem)<need||color(rem)<need)return false;while(rem){int v=first(rem);rem&=~(U(1)<<v);if(search(rem&adj[v],need-1,form))return true;if(count(rem)<need)return false;}return false;}
void inspect(){Mask p=0;for(int d:P)p|=bit(d);vector<Mask> orbit;for(int f=0;f<4;f++)for(int d:P){Mask b=0;for(int e:P)b|=bit(M[F[f][e]][I[F[f][d]]]);if(b<p)return;orbit.push_back(b);}sort(orbit.begin(),orbit.end());orbit.erase(unique(orbit.begin(),orbit.end()),orbit.end());++reps;normalized+=orbit.size();assert(80*orbit.size()%k==0);weight+=80*orbit.size()/k;
 for(int form=0;form<2;form++){vector<int> C;for(int a:P)for(int b:P)C.insert(C.end(),cell[form][a][b].begin(),cell[form][a][b].end());assert(C.size()<=size_t(2*k*k)&&C.size()<128);maxcap[form]=max(maxcap[form],(long long)C.size());if(C.size()<9)continue;for(int i=0;i<(int)C.size();i++){adj[i]=0;for(int j=0;j<(int)C.size();j++){int d=dist(form,C[i],C[j]);if(d&&(p&bit(d)))adj[i]|=U(1)<<j;}}if(search((U(1)<<C.size())-1,9,form)){++large[form];cout<<"LARGE "<<form<<" palette";for(int d:P)cout<<" "<<d;cout<<"\n";}}
}
void gen(int next){if((int)P.size()==k){inspect();return;}for(int d=next;d<=q-(k-(int)P.size());d++){P.push_back(d);gen(d+1);P.pop_back();}}
long long choose(int n,int r){long long a=1;for(int j=1;j<=r;j++)a=a*(n-j+1)/j;return a;}
int main(int argc,char**argv){if(argc!=2)return 2;k=stoi(argv[1]);if(k<2||k>6)return 2;for(int a=0;a<q;a++)for(int b=0;b<q;b++){M[a][b]=mul(a,b);S[a][b]=sub(a,b);}bool sq[q]={};for(int a=1;a<q;a++){for(int b=1;b<q;b++)if(M[a][b]==1){assert(!I[a]);I[a]=b;}assert(I[a]);sq[M[a][a]]=true;}for(ns=1;sq[ns];ns++);assert(count_if(sq,sq+q,[](bool x){return x;})==40);for(int a=0;a<q;a++){F[0][a]=a;for(int f=1;f<4;f++){int b=F[f-1][a];F[f][a]=M[M[b][b]][b];}int b=F[3][a];assert(M[M[b][b]][b]==a);}
 for(int form=0;form<2;form++){int v=form?q:q+1;assert(dist(form,0,v)==1);for(int a=0;a<N;a++){int d=dist(form,0,a),e=dist(form,v,a);if(d&&e)cell[form][d][e].push_back(a);}for(int d=1;d<q;d++)for(int e=1;e<q;e++)assert(cell[form][d][e].size()<=2);}
 gen(2);assert(normalized==choose(79,k-1));assert(weight==choose(80,k));cout<<"COMPLETE k "<<k<<" nonsquare "<<ns<<" representatives "<<reps<<" normalized "<<normalized<<" full "<<weight<<"\n";for(int f=0;f<2;f++)cout<<"form "<<f<<" nodes "<<nodes[f]<<" capacity "<<maxcap[f]<<" large "<<large[f]<<"\n";
}
