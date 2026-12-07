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
 int n=6561;vector<unsigned short>plus,canon,opp;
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
 Conflicts conflicts(M,x,group,owner);return conflicts.run()?4:3;
}


int main(int argc,char**argv){
 if(argc!=4)return 2;ifstream f(argv[1]),data(argv[2]);ofstream out(argv[3]);vector<Model>models;int n;
 while(f>>n){Model m{};m.s=n;m.blocks.resize(n);for(auto&q:m.blocks){for(int&x:q)f>>x;for(int i:q)for(int j:q)m.covered[i][j]=true;}models.push_back(m);}
 Add G;int id,word,dim,index=0;
 while(data>>id>>word>>dim){if(dim!=6)abort();array<int,18>x;for(int&v:x)data>>v;const auto&M=models[id];
  array<unsigned char,6561> occupied{};array<bool,729>structural{};
  for(int a:x)structural[a]=true;
  for(auto q:M.blocks){for(int a:q)for(int b:q)if(a<b)for(int v:{G.add(x[a],x[b]),G.add(x[a],G.opp[x[b]])})occupied[v]=true;}
  for(int h=0;h<18;h++)for(int u=0;u<h;u++){structural[G.add(x[h],x[u])]=true;structural[G.add(x[h],G.opp[x[u]])]=true;}
  int unowned=0,radial=0,pass=0;
  for(int z=1;z<729;z++)if(G.canon[z]==z&&!structural[z]&&!occupied[z]){
   unowned++;bool good=true;auto forbidden=occupied;forbidden[z]=1;
   for(int v:x)for(int a:{G.add(z,v),G.add(z,G.opp[v])}){if(occupied[a])good=false;forbidden[a]=true;}
   if(!good)continue;radial++;
   Conflicts test(M,x,G,forbidden);if(!test.run())continue;
   pass++;out<<index<<' '<<id<<' '<<word<<' '<<z;for(int y:x)out<<' '<<y;out<<'\n';
  }
  cout<<index++<<' '<<id<<' '<<word<<' '<<unowned<<' '<<radial<<' '<<pass<<endl;
 }}
