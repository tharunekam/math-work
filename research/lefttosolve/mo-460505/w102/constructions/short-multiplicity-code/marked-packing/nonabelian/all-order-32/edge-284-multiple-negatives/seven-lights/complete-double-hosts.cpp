#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
constexpr int N=2187;
struct Group{
 vector<uint16_t>t;array<int,N>neg{},can{};
 Group():t(N*N){for(int a=0;a<N;a++)for(int b=0;b<N;b++)t[a*N+b]=(a%3+b%3)%3+3*t[(a/3)*N+b/3];for(int a=0;a<N;a++){neg[a]=t[a*N+a];can[a]=min(a,neg[a]);}}
 int sum(int a,int b)const{return t[a*N+b];}int cp(int a,int b)const{return can[sum(a,b)];}
 using Plane=array<int,13>;
 Plane plane(int a,int b,int c)const{Plane P{};int q=0;for(int x:{0,a,neg[a]})for(int y:{0,b,neg[b]})for(int z:{0,c,neg[c]}){
  int u=sum(sum(x,y),z);if(u&&u==can[u])P[q++]=u;
 }if(q!=13){P.fill(0);return P;}sort(P.begin(),P.end());return P;}
};
struct Host{array<int,4>q{};array<int,9>o{};};
struct Layout{array<vector<int>,15>b;};
struct Search{
 const Group&g;const Layout&L;array<int,20>x{};int id,shape,word;ofstream&out;
 array<vector<Host>,15>domain;array<const Host*,15>active{};array<array<int,6>,6> edge{};
 uint64_t nodes=0,good=0;
 bool check()const{
  array<uint8_t,N>marked{};array<uint16_t,N>owned{};vector<int>K;
  auto insert=[&](int v){if(!marked[v]){marked[v]=1;K.push_back(v);}};
  for(int v:x)insert(v);
  for(int j=0;j<15;j++)if(active[j]){for(int v:active[j]->q)insert(v);
   for(int v:active[j]->o){if(owned[v])return false;owned[v]=1u<<j;}}
  for(size_t i=0;i<K.size();i++)for(size_t j=0;j<i;j++)if(marked[g.cp(K[i],K[j])]||marked[g.cp(K[i],g.neg[K[j]])])return false;
  array<uint8_t,N> planeM{};array<uint16_t,N>membership{};
  for(int j=0;j<15;j++)if(active[j])for(int v:active[j]->q)membership[v]|=1u<<j;
  for(int i=0;i<6;i++){int h=x[i];
   for(int v:K)if(v!=h){
    uint16_t both=membership[h]&membership[v];for(int z:{g.cp(h,v),g.cp(h,g.neg[v])}){
     if(owned[z]&&owned[z]!=both)return false;
     if(!both){unsigned other=planeM[z]&~(1u<<i);
      while(other){int a=__builtin_ctz(other);other&=other-1;if(active[edge[i][a]])return false;}}
     planeM[z]|=1u<<i;
    }}
  }return true;
 }
 bool init(){
  for(int j=0;j<15;j++){auto B=L.b[j];edge[B[0]][B[1]]=edge[B[1]][B[0]]=j;}
  for(int j=0;j<15;j++){
   auto B=L.b[j];int a=x[B[0]],b=x[B[1]];
   set<Group::Plane>planes;
   if(B.size()>=3)planes.insert(g.plane(a,b,x[B[2]]));
   else for(int u=1;u<N;u++)if(u==g.can[u]){auto P=g.plane(a,b,u);if(P[0])planes.insert(P);}
   for(auto P:planes){
    if(!P[0])continue;vector<int>required;
    for(int p=0;p<20;p++)if(binary_search(P.begin(),P.end(),x[p])){
     if(p<13&&find(B.begin(),B.end(),p)==B.end()){required.resize(5);break;}
     required.push_back(x[p]);}
    if(required.size()>4)continue;
    bool baseFits=true;for(int t:B)if(!binary_search(P.begin(),P.end(),x[t]))baseFits=false;if(!baseFits)continue;
    for(int k=0;k<13;k++)for(int l=0;l<k;l++){
     int c=P[k],d=P[l];if(c==a||c==b||d==a||d==b)continue;
     Host Q;Q.q={a,b,c,d};bool ok=true;for(int v:required)if(find(Q.q.begin(),Q.q.end(),v)==Q.q.end())ok=false;if(!ok)continue;
     int k0=0;for(int v:P)if(find(Q.q.begin(),Q.q.end(),v)==Q.q.end())Q.o[k0++]=v;
     if(k0!=9)abort();active[j]=&Q;ok=check();active[j]=nullptr;if(ok)domain[j].push_back(Q);
    }
   }if(domain[j].empty())return false;
  }return true;
 }
 void dfs(int left){
  nodes++;if(!left){good++;out<<id<<' '<<shape<<' '<<word;
   for(int v:x)out<<' '<<v;for(auto H:active)for(int v:H->q)out<<' '<<v;out<<'\n';return;}
  int choose=-1;vector<const Host*>potential;
  for(int j=0;j<15;j++)if(!active[j]){
    vector<const Host*>possible;for(auto&c:domain[j]){active[j]=&c;if(check())possible.push_back(&c);active[j]=nullptr;if(choose>=0&&possible.size()>=potential.size())break;}
    if(!possible.size())return;
    if(choose<0||possible.size()<potential.size()){choose=j;potential=move(possible);}
  }
  for(auto c:potential){active[choose]=c;dfs(left-1);active[choose]=nullptr;}
 }
};
int main(int argc,char**argv){if(argc!=4)return 2;Group g;ifstream file(argv[1]),input(argv[2]);ofstream out(argv[3]);vector<Layout> layouts;
 for(;;){int k;if(!(file>>k))break;Layout L;for(int j=0;j<15;j++){if(j)file>>k;L.b[j].resize(k);for(auto&v:L.b[j])file>>v;}layouts.push_back(L);}
 int i,s,w;while(input>>i>>s>>w){Search search{g,layouts[s],{},i,s,w,out};for(int&v:search.x)input>>v;
  if(search.init())search.dfs(15);cout<<i<<' '<<s<<' '<<search.nodes<<' '<<search.good<<" sizes";for(auto& d:search.domain)cout<<' '<<d.size();cout<<'\n'<<flush;}
}
