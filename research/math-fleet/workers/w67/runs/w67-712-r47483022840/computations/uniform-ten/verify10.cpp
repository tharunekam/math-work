// Independent verifier. Input: one (colex ordinary mask, edges, maximum arcs)
// triple per line. The ordinary census instead starts with the graph link at
// a fixed labelled vertex. Arc optima are maximum cliques in compatibility graphs.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <stdexcept>
#include <vector>
using namespace std;
using U=__uint128_t;
int low(U x){auto lo=uint64_t(x);return lo?countr_zero(lo):64+countr_zero(uint64_t(x>>64));}
int card(U x){return popcount(uint64_t(x))+popcount(uint64_t(x>>64));}
U parse(const string& s){U x=0;for(char c:s){if(c<'0'||c>'9')throw runtime_error("bad mask");x=10*x+(c-'0');}return x;}

void check(bool a){if(!a)throw runtime_error("verification failed");}
struct Clique{
  U adj[90]{};int best=0; long long nodes=0;
  void go(U p,int depth){
    nodes++;if(!p){best=max(best,depth);return;}
    array<int,90> verts{},labels{};int n=0,colour=0;
    U remain=p;
    while(remain){++colour;U layer=remain;while(layer){
      int v=low(layer);U b=U(1)<<v;verts[n]=v;labels[n++]=colour;
      remain^=b;layer&=~b;layer&=~adj[v];
    }}
    for(int k=n-1;k>=0;k--){if(depth+labels[k]<=best)return;
      int v=verts[k];go(p&adj[v],depth+1);p^=U(1)<<v;
    }
  }
};
// Each distinct legal link to a nine-vertex ordinary parent is checked before
// quotienting by any relabelling. Edge decisions proceed by vertex neighbourhood.
struct Parent{
  U base;int e,idx[10][10][10]{},linkIdx[9][9]{};vector<array<int,3>> tri;
  unsigned higher[9]{},blocked[9][9]{};int minimum,best=-1,topArcs=-1;
  long long arcNodes=0,linkNodes=0,extensions=0;map<int,int> maxAt;map<int,long long> sizeAt;
  Parent(U g,int edges):base(g),e(edges),minimum(75-edges){
    for(int k=2;k<10;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
      array<int,3> t={i,j,k};int id=tri.size();tri.push_back(t);do{idx[t[0]][t[1]][t[2]]=id;}while(next_permutation(t.begin(),t.end()));}
    int p=0;for(int j=1;j<9;j++)for(int i=0;i<j;i++){higher[i]|=1u<<j;linkIdx[i][j]=linkIdx[j][i]=p++;}
    for(U f=g;f;f&=f-1){auto[i,j,k]=tri[low(f)];blocked[i][j]|=1u<<k;}
  }
  void consume(uint64_t link,int edges){
    extensions++;U g=base|(U(link)<<84);vector<pair<int,int>> arcs;
    for(int i=0;i<10;i++)for(int j=0;j<10;j++)if(i!=j)arcs.emplace_back(i,j);
    Clique c;for(int u=0;u<90;u++)for(int v=0;v<90;v++)if(u!=v){auto[i,j]=arcs[u];auto[k,l]=arcs[v];if(i==l&&j==k)continue;
      if(i==k&&((g>>idx[i][j][l])&1))continue;c.adj[u]|=U(1)<<v;}
    c.go((U(1)<<90)-1,0);arcNodes+=c.nodes;int E=e+edges;sizeAt[E]++;maxAt[E]=max(maxAt[E],c.best);best=max(best,2*E+c.best);topArcs=max(topArcs,c.best);
  }
  void visit(int i,array<unsigned,9> banned,int took,uint64_t link){
    linkNodes++;int left=0;for(int j=i;j<9;j++)left+=popcount(higher[j]&~banned[j]);if(took+left<minimum)return;
    if(i>=8){consume(link,took);return;}
    unsigned available=higher[i]&~banned[i];
    for(unsigned row=available;;row=(row-1)&available){auto next=banned;uint64_t nlink=link;
      for(unsigned s=row;s;s&=s-1){int j=countr_zero(s);nlink|=uint64_t(1)<<linkIdx[i][j];next[j]|=row&blocked[i][j];}
      visit(i+1,next,took+popcount(row),nlink);if(!row)break;
    }
  }
};
int main(){
  // Finite convex fork inequality rules out score >=184 when E<=74.
  for(int E=0;E<=74;E++)for(int A=0;A<=45;A++){int d=A/10,r=A%10;
    check(A+2*E<=183 || E+10*d*(d-1)/2+r*d>120);}
  string token;int e,a,parents=0,best=-1;long long arcs=0,links=0,extensions=0;
  map<int,int> tops;map<int,long long> counts;
  while(cin>>token>>e>>a){if(e<53)continue;U raw=parse(token);check(card(raw)==e);parents++;
    Parent p(raw,e);p.visit(0,{},0,0);best=max(best,p.best);links+=p.linkNodes;arcs+=p.arcNodes;extensions+=p.extensions;
    for(auto[E,v]:p.maxAt)tops[E]=max(tops[E],v);for(auto[E,v]:p.sizeAt)counts[E]+=v;
  }
  check(parents==28 && best==183);
  cout<<"{\"nine_parents\":"<<parents<<",\"distinct_parent_link_pairs\":"<<extensions<<",\"neighbourhood_nodes\":"<<links
      <<",\"compatibility_clique_nodes\":"<<arcs<<",\"max_score\":"<<best<<",\"extensions_max_arcs\":[";
  bool comma=false;for(auto[E,c]:counts){if(comma)cout<<",";comma=true;cout<<"["<<E<<","<<c<<","<<tops[E]<<"]";}cout<<"]}\n";
}
