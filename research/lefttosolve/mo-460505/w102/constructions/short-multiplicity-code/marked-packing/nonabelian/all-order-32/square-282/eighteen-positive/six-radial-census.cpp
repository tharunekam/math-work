#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <tuple>
#include <vector>
using namespace std;
constexpr int P3[]={1,3,9,27,81,243,729,2187,6561,19683,59049};
struct Vec{unsigned one=0,two=0;};
Vec convert(int number,int n){Vec v;for(int j=0;j<n;j++,number/=3){if(number%3==1)v.one|=1u<<j;if(number%3==2)v.two|=1u<<j;}return v;}
Vec dual(Vec v,int n,int sign){if(sign){unsigned bit=1u<<(n-1),s=(v.one^v.two)&bit;v.one^=s;v.two^=s;}return v;}
int dot(Vec v,Vec w){return (__builtin_popcount((v.one&w.one)|(v.two&w.two))+2*__builtin_popcount((v.one&w.two)|(v.two&w.one)))%3;}
struct Spaces{
 int n,sign,w;vector<Vec> v,d;vector<int> piv,basis;vector<vector<int>>options,sets;
 Spaces(int N,int S,int W):n(N),sign(S),w(W){for(int t=0;t<P3[n];t++){v.push_back(convert(t,n));d.push_back(dual(v.back(),n,sign));}basis.resize(w);pivots(0);}
 void dfs(int t){
  if(t<0){sets.push_back(basis);return;}
  for(int a:options[t]){bool valid=true;for(int j=t+1;j<w;j++)if(dot(v[a],d[basis[j]])){valid=false;break;}
   if(valid){basis[t]=a;dfs(t-1);}}
 }
 void pivots(int start){
  if(int(piv.size())!=w){for(int i=start;i<=n-w+int(piv.size());i++){piv.push_back(i);pivots(i+1);piv.pop_back();}return;}
  options.assign(w,{});
  for(int i=0;i<w;i++){int p=piv[i];vector<int> ts{P3[p]};
   for(int j=p+1;j<n;j++)if(!binary_search(piv.begin(),piv.end(),j)){int size=ts.size();for(int h=0;h<size;h++){ts.push_back(ts[h]+P3[j]);ts.push_back(ts[h]+2*P3[j]);}}
   for(auto t:ts)if(!dot(v[t],d[t]))options[i].push_back(t);
   if(options[i].empty())return;
  }
  dfs(w-1);
 }
};
struct Model{
 int row,word,s,rank,neg,w,rad,dim; vector<array<int,4>> blocks;array<int,18> fixed{};array<Vec,18> column{};bool covered[18][18]{};
};
struct Add {
 int n=729;vector<unsigned short>plus,canon,opp;
 Add():plus(n*n),canon(n),opp(n){
  for(int a=0;a<n;a++)for(int b=0;b<n;b++)plus[a*n+b]=(a%3+b%3)%3+3*plus[(a/3)*n+b/3];
  for(int a=0;a<n;a++){opp[a]=plus[a*n+a];canon[a]=min<unsigned short>(a,opp[a]);}
 }
 int add(int x,int y)const{return canon[plus[x*n+y]];}
};
#include "signed-edge-conflicts.hpp"
int check(const Model& M,array<int,18>& x,const Add& group){
 array<unsigned char,6561> mark{},owner{};
 for(int i=0;i<18;i++){x[i]=group.canon[x[i]];if(!x[i]||mark[x[i]])return 0;mark[x[i]]=1;}
 for(int i=0;i<18;i++)for(int j=0;j<i;j++)
  if(mark[group.add(x[i],x[j])]||mark[group.add(x[i],group.opp[x[j]])])return 1;
 for(int b=0;b<M.s;b++){const auto& q=M.blocks[b];
  for(int i=0;i<4;i++)for(int j=0;j<i;j++)
   for(int t:{group.add(x[q[i]],x[q[j]]),group.add(x[q[i]],group.opp[x[q[j]]])}){
    if(owner[t]&&owner[t]!=1+b)return 2;owner[t]=1+b;
   }
 }
 for(int i=0;i<5;i++){int missed=0;
  for(int j=0;j<18;j++)if(i!=j&&!M.covered[i][j]){
   if(owner[group.add(x[i],x[j])]||owner[group.add(x[i],group.opp[x[j]])]){
    if(++missed>2)return 3;
   }
  }
 }
 // All rank-six realizations have their weight-twelve pivot in this six-flat.
 // Cover each possible z by a known signed secant or a known point/ordinary secant.
 array<bool,729>forbidden{};
 for(int y:x)forbidden[y]=1;
 for(int i=0;i<18;i++)for(int j=0;j<i;j++){forbidden[group.add(x[i],x[j])]=1;forbidden[group.add(x[i],group.opp[x[j]])]=1;}
 for(int q=1;q<729;q++)if(owner[q])for(int y:x){forbidden[group.add(y,q)]=1;forbidden[group.add(y,group.opp[q])]=1;}
 for(int z=1;z<729;z++)if(group.canon[z]==z&&!forbidden[z]){
  auto blocked=owner;blocked[z]=1;
  for(int y:x){blocked[group.add(z,y)]=1;blocked[group.add(z,group.opp[y])]=1;}
  Conflicts test(M,x,group,blocked);if(test.run())return 4;
 }
 return 3;
}
int main(int argc,char**argv){
 if(argc!=3)return 2;
 ifstream file(argv[1]);ofstream out(argv[2]);Add group;
 map<tuple<int,int,int>,Spaces> geom;array<uint64_t,5> all{};int done=0;
 for(;;){Model M;if(!(file>>M.row>>M.word>>M.s>>M.rank>>M.neg>>M.w>>M.rad>>M.dim))break;
  if(M.dim!=6||M.rank>10)return 3;
  M.blocks.resize(M.s);
  for(auto& q:M.blocks){for(int& j:q)file>>j;for(int i:q)for(int j:q)M.covered[i][j]=true;}
  for(int j=0;j<M.rad+M.rank;j++)for(int i=0;i<18;i++){int t;file>>t;if(j<M.rad)M.fixed[i]+=P3[j]*t;else if(t==1)M.column[i].one|=1u<<(j-M.rad);else if(t==2)M.column[i].two|=1u<<(j-M.rad);}
  auto key=make_tuple(M.rank,M.neg,M.w);auto [it,filled]=geom.try_emplace(key,M.rank,M.neg,M.w);const Spaces& spp=it->second;
  vector<array<uint8_t,18>> ev(P3[M.rank]);
  for(int v=0;v<P3[M.rank];v++)for(int i=0;i<18;i++)ev[v][i]=dot(spp.v[v],M.column[i]);
  array<uint64_t,5> cnt{};
  for(const auto& bs:spp.sets){array<int,18> x=M.fixed;for(int j=0;j<M.w;j++)for(int i=0;i<18;i++)x[i]+=P3[M.rad+j]*ev[bs[j]][i];
   int status=check(M,x,group);++cnt[status];
   if(status==4&&cnt[4]==1){out<<M.row<<" "<<M.word<<" "<<M.dim;for(int u:x)out<<" "<<u;out<<endl;}
  }
  cout<<M.row<<" "<<M.word<<" "<<M.dim;for(auto n:cnt)cout<<" "<<n;cout<<endl;for(int i=0;i<5;i++)all[i]+=cnt[i];done++;
  if(done%500==0){cerr<<done<<" models, "<<all[4]<<" locally possible\n";}
 }
 cout<<done;for(auto a:all)cout<<" "<<a;cout<<endl;
}
