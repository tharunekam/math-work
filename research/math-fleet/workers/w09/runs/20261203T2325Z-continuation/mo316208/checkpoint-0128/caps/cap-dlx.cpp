#include <algorithm>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <vector>
using namespace std;
struct DSU {
  vector<int> par, sz;
  vector<pair<int,int>> hist;
  explicit DSU(int n):par(n),sz(n,1){iota(par.begin(),par.end(),0);}
  int find(int v){while(par[v]!=v)v=par[v];return v;}
  bool link(int a,int b){a=find(a);b=find(b);if(a==b)return false;if(sz[a]<sz[b])swap(a,b);par[b]=a;sz[a]+=sz[b];hist.emplace_back(a,b);return true;}
  void undo(size_t t){while(hist.size()>t){auto [a,b]=hist.back();hist.pop_back();sz[a]-=sz[b];par[b]=b;}}
};
struct Node{int l,r,u,d,c,row;};
struct Solver{
 vector<Node> node;
 vector<int> size,chosen;
 vector<vector<pair<int,int>>> edges;
 DSU dsu;
 chrono::steady_clock::time_point until;
 long long steps=0;
 bool timeout=false;
 Solver(int n,int m,int t):size(m+1),dsu(n),until(chrono::steady_clock::now()+chrono::seconds(t)){
  for(int i=0;i<=m;i++)node.push_back({(i+m)%(m+1),(i+1)%(m+1),i,i,i,-1});
 }
 void row(const vector<int>&cs,const vector<pair<int,int>>&es){
  int rid=edges.size(),start=node.size();edges.push_back(es);
  for(int c:cs){int i=node.size(),p=node[c].u;node.push_back({i-1,i+1,p,c,c,rid});node[p].d=i;node[c].u=i;size[c]++;}
  node[start].l=node.size()-1;node.back().r=start;
 }
 void cover(int c){node[node[c].l].r=node[c].r;node[node[c].r].l=node[c].l;for(int i=node[c].d;i!=c;i=node[i].d)for(int j=node[i].r;j!=i;j=node[j].r){node[node[j].u].d=node[j].d;node[node[j].d].u=node[j].u;size[node[j].c]--;}}
 void uncover(int c){for(int i=node[c].u;i!=c;i=node[i].u)for(int j=node[i].l;j!=i;j=node[j].l){size[node[j].c]++;node[node[j].u].d=j;node[node[j].d].u=j;}node[node[c].l].r=c;node[node[c].r].l=c;}
 bool run(){
  if((++steps&1023)==0 && chrono::steady_clock::now()>until){timeout=true;return false;}
  int c=node[0].r;if(!c)return true;
  for(int i=node[c].r;i;i=node[i].r)if(size[i]<size[c]){c=i;if(!size[c])break;}
  if(!size[c])return false;
  cover(c);
  for(int i=node[c].d;i!=c;i=node[i].d){
   int rid=node[i].row;size_t h=dsu.hist.size();bool ok=true;
   for(auto [a,b]:edges[rid])if(!dsu.link(a,b)){ok=false;break;}
   if(ok){
    for(int j=node[i].r;j!=i;j=node[j].r)cover(node[j].c);
    chosen.push_back(rid);
    if(run())return true;
    chosen.pop_back();
    for(int j=node[i].l;j!=i;j=node[j].l)uncover(node[j].c);
   }
   dsu.undo(h);if(timeout)break;
  }
  uncover(c);return false;
 }
};
int main(){int n,m,t,rows;cin>>n>>m>>t>>rows;Solver s(n,m,t);
 for(int h=0;h<rows;h++){int cs,es;cin>>cs>>es;vector<int>c(cs);vector<pair<int,int>>e(es);for(int&i:c)cin>>i;for(auto&[a,b]:e)cin>>a>>b;s.row(c,e);}
 bool res=s.run();cout<<(res?"SAT":s.timeout?"UNKNOWN":"UNSAT")<<" "<<s.steps<<"\n";
 if(res)for(int i:s.chosen)for(auto [a,b]:s.edges[i])cout<<a<<" "<<b<<"\n";
}
