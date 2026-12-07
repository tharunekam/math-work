#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>
using namespace std;
static constexpr int pow3[]={1,3,9,27,81,243,729,2187,6561,19683,59049,177147};
struct Vec{unsigned a=0,b=0;};
Vec bits(int x,int d){Vec v;for(int i=0;i<d;i++,x/=3){if(x%3==1)v.a|=1u<<i;if(x%3==2)v.b|=1u<<i;}return v;}
int dot(Vec x,Vec y){return (__builtin_popcount((x.a&y.a)|(x.b&y.b))+2*__builtin_popcount((x.a&y.b)|(x.b&y.a)))%3;}
Vec dual(Vec v,int r,int sign){if(sign){unsigned p=1u<<(r-1),a=v.a&p,b=v.b&p;v.a^=a|b;v.b^=a|b;}return v;}
struct Model{int shape,mask,neg,n,r,sign,w,m,k;array<array<int,4>,6>B;array<array<int,17>,17>used{};
 array<int,17>base{};vector<array<uint8_t,17>> evals;array<uint64_t,6> c{};};
using Key=tuple<int,int,int>;
static int addv[729][729],opp[729],canon[729];
static ofstream winners("surviving-isotropic-284.txt");
int physical(Model& M, const vector<int>& rows){
 array<int,17>X{};int k=0;for(int i=0;i<M.n;i++)X[i]=M.base[i];
 for(int v:rows){auto& E=M.evals[v];int mul=pow3[M.k+k++];for(int i=0;i<M.n;i++)X[i]+=mul*E[i];}
 uint8_t marked[729]={};for(int i=0;i<M.n;i++){X[i]=canon[X[i]];if(!X[i]||marked[X[i]])return 0;marked[X[i]]=1;}
 for(int i=0;i<M.n;i++)for(int j=0;j<i;j++){
  if(marked[canon[addv[X[i]][X[j]]]]||marked[canon[addv[X[i]][opp[X[j]]]]])return 1;
 }
 uint8_t owned[729]={};for(int b=0;b<6;b++){auto q=M.B[b];for(int i=0;i<4;i++)for(int j=0;j<i;j++){
  int a=X[q[i]],c=X[q[j]];for(int z:{canon[addv[a][c]],canon[addv[a][opp[c]]]}){if(owned[z]&&owned[z]!=1+b)return 2;owned[z]=1+b;}
 }}
 for(int i=0;i<4;i++)for(int j=4;j<M.n;j++)if(!M.used[i][j]){
  int a=X[i],c=X[j];for(int z:{canon[addv[a][c]],canon[addv[a][opp[c]]]}){if(owned[z]&&owned[z]!=11+i)return 3;owned[z]=11+i;}
 }
 winners<<M.shape<<' '<<M.mask<<' '<<M.neg<<' '<<M.m;
 for(int i=0;i<M.n;i++)winners<<' '<<X[i];winners<<'\n';return 4;
}
struct Enumerator{
 int r,s,w;vector<Model>& models;vector<Vec> form,weighted;vector<int> pivots;
 vector<vector<int>> choices;vector<int> basis;uint64_t spaces=0;
 Enumerator(int rank,int sig,int target,vector<Model>& Ms):r(rank),s(sig),w(target),models(Ms){for(int x=0;x<pow3[r];x++){form.push_back(bits(x,r));weighted.push_back(dual(form.back(),r,s));}basis.resize(w);}
 void combine(int j){if(j<0){spaces++;for(auto& M:models)M.c[physical(M,basis)]++;return;}
 for(int x:choices[j]){bool ok=true;for(int i=j+1;i<w;i++)if(dot(weighted[x],form[basis[i]])){ok=false;break;}if(ok){basis[j]=x;combine(j-1);}}}
 void pivot(int next){
  if(int(pivots.size())!=w){for(int j=next;j<=r-(w-int(pivots.size()));j++){pivots.push_back(j);pivot(j+1);pivots.pop_back();}return;}
  choices.assign(w,{});for(int j=0;j<w;j++){int p=pivots[j];vector<int> rr{pow3[p]};for(int t=p+1;t<r;t++)if(!binary_search(pivots.begin(),pivots.end(),t)){int n=rr.size();for(int a=0;a<n;a++){rr.push_back(rr[a]+pow3[t]);rr.push_back(rr[a]+2*pow3[t]);}}
   for(int x:rr)if(!dot(weighted[x],form[x]))choices[j].push_back(x);if(choices[j].empty())return;
  }combine(w-1);
 }
};
int main(int argc,char**argv){
 if(argc!=2)return 1;
 for(int x=0;x<729;x++)for(int y=0;y<729;y++)addv[x][y]=(x%3+y%3)%3+3*addv[x/3][y/3];
 for(int i=0;i<729;i++){opp[i]=addv[i][i];canon[i]=min(i,opp[i]);}
 ifstream input(argv[1]);Model M;map<Key,vector<Model>>models;
 while(input>>M.shape>>M.mask>>M.neg>>M.n>>M.r>>M.sign>>M.w>>M.m>>M.k){
  if(M.m>6||M.m!=M.k+M.w)return 2;M.base.fill(0);for(auto&x:M.used)x.fill(0);M.c.fill(0);
  for(int b=0;b<6;b++){auto& q=M.B[b];for(int&i:q)input>>i;for(int a:q)for(int c:q)M.used[a][c]=1;}
  array<Vec,17> col{};for(int j=0;j<M.k+M.r;j++)for(int i=0;i<M.n;i++){int x;input>>x;
   if(j<M.k)M.base[i]+=x*pow3[j];else if(x==1)col[i].a|=1u<<(j-M.k);else if(x==2)col[i].b|=1u<<(j-M.k);}
  M.evals.resize(pow3[M.r]);for(int v=0;v<pow3[M.r];v++){auto b=bits(v,M.r);for(int j=0;j<M.n;j++)M.evals[v][j]=dot(b,col[j]);}
  models[{M.r,M.sign,M.w}].push_back(M);
 }
 array<uint64_t,5> all{};for(auto& [key,ms]:models){auto [r,s,w]=key;Enumerator e(r,s,w,ms);e.pivot(0);cout<<"form "<<r<<' '<<s<<' '<<w<<" spaces "<<e.spaces<<" systems "<<ms.size()<<'\n';
  for(auto& m:ms){cout<<m.shape<<' '<<m.mask<<' '<<m.neg<<" ranks "<<m.m<<" counts";for(int i=0;i<5;i++){cout<<' '<<m.c[i];all[i]+=m.c[i];}cout<<'\n';}
 }
 cout<<"all";for(auto n:all)cout<<' '<<n;cout<<'\n';
}
