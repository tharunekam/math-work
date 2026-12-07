#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct V { unsigned a=0,b=0; };
V minusV(V x){return {x.b,x.a};}
V add(V x,V y){return {(x.a&~(y.a|y.b))|(y.a&~(x.a|x.b))|(x.b&y.b),
                          (x.b&~(y.a|y.b))|(y.b&~(x.a|x.b))|(x.a&y.a)};}
bool zero(V x){return !(x.a|x.b);}
unsigned key(V x){unsigned lo=(x.a|x.b)&-(x.a|x.b);if(x.b&lo)swap(x.a,x.b);return x.a|(x.b<<13);}
unsigned tern(V in){unsigned c=0,p=1;for(int i=0;i<13;i++,p*=3)c+=p*(((in.a>>i)&1u)+2*((in.b>>i)&1u));return c;}
struct DSU {int par[30];DSU(){iota(par,par+30,0);}int root(int i){return i==par[i]?i:par[i]=root(par[i]);}
 bool join(int i,int j){i=root(i);j=root(j);par[i]=j;return i!=j;}};
struct Model{
 int n,high;array<array<int,4>,15> blocks{};array<array<bool,13>,13> together{};array<bool,13> used{};
};
int solve(const Model& M,array<V,15> A,array<V,13>& X,int&dim){
 int piv[13],r=0;int free[13],nf=0;
 for(int j=0;j<13;j++){
  const unsigned bit=1u<<j;int e=r;
  while(e<M.n&&!((A[e].a|A[e].b)&bit))e++;
  if(e==M.n){free[nf++]=j;continue;}
  swap(A[r],A[e]);if(A[r].b&bit)A[r]=minusV(A[r]);
  for(int i=0;i<M.n;i++)if(i!=r){if(A[i].a&bit)A[i]=add(A[i],minusV(A[r]));else if(A[i].b&bit)A[i]=add(A[i],A[r]);}
  piv[r++]=j;
 }
 dim=nf;if(nf<5)return 0;
 for(int j=0;j<nf;j++){
  X[free[j]].a|=1u<<j;const unsigned bit=1u<<free[j];
  for(int i=0;i<r;i++){if(A[i].a&bit)X[piv[i]].b|=1u<<j;else if(A[i].b&bit)X[piv[i]].a|=1u<<j;}
 }
 unsigned marks[13];for(int i=0;i<13;i++){if(zero(X[i]))return 0;marks[i]=key(X[i]);
  for(int j=0;j<i;j++)if(marks[j]==marks[i])return 0;}
 for(int i=0;i<13;i++)for(int j=0;j<i;j++){
  auto x=key(add(X[i],X[j])),y=key(add(X[i],minusV(X[j])));
  for(auto z:marks)if(z==x||z==y)return 1;
 }
 // Map the ordinary secant points of every complete quadrangle to its host.
 vector<pair<unsigned,int>> claims;
 for(int h=0;h<M.n;h++){auto b=M.blocks[h];for(int i=0;i<4;i++)for(int j=0;j<i;j++){
  for(V t:{X[b[j]],minusV(X[b[j]])})claims.emplace_back(key(add(X[b[i]],t)),h);
 }}
 sort(claims.begin(),claims.end());
 for(size_t j=1;j<claims.size();j++)if(claims[j].first==claims[j-1].first&&claims[j].second!=claims[j-1].second)return 2;
 for(int i=0;i<M.high;i++)for(int j=0;j<13;j++)if(i!=j&&!M.together[i][j]){
  for(V t:{X[j],minusV(X[j])}){auto k=key(add(X[i],t));auto it=lower_bound(claims.begin(),claims.end(),make_pair(k,-1));
   if(it!=claims.end()&&it->first==k)return 3;}
 }
 return 4;
}
int main(int argc,char**argv){
 if(argc!=4)return 2;ifstream f(argv[1]);ofstream out(argv[3]);int id=0,total=0;
 for(;;){Model M{};M.high=stoi(argv[2]);if(!(f>>M.n))break;
  DSU g;array<V,15>A{};vector<pair<int,unsigned>>spin;
  for(int i=0;i<M.n;i++){for(int&j:M.blocks[i]){f>>j;A[i].a|=1u<<j;if(!g.join(13+i,j))spin.emplace_back(i,1u<<j);}
   for(int u:M.blocks[i])for(int v:M.blocks[i])M.together[u][v]=true;}
  uint64_t size=1u<<spin.size();array<uint64_t,5> cnt{};array<uint64_t,14> dims{};
  for(uint64_t t=0;t<size;t++){
   if(t){auto [i,b]=spin[__builtin_ctzll(t)];A[i].a^=b;A[i].b^=b;}
   array<V,13> X{};int d;int k=solve(M,A,X,d);cnt[k]++;
   if(k==4){dims[d]++;total++;out<<id<<' '<<t<<' '<<d;for(auto x:X)out<<' '<<min(tern(x),tern(minusV(x)));out<<'\n';}
  }
  cout<<id++<<' '<<size;for(auto n:cnt)cout<<' '<<n;cout<<" dims";for(auto n:dims)cout<<' '<<n;cout<<'\n'<<flush;
 }
}
