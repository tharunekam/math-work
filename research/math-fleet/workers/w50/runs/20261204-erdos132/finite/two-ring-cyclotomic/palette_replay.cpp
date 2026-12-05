#include <algorithm>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
struct Search {
 int m,n,N,D,kmax; vector<vector<int>> a; vector<int> cnt,chosen;
 uint64_t nodes=0,leaves=0,hits=0; int distinct=0; string name;
 Search(int m_,int n_,int D_,const vector<vector<int>>& a_,string name_):m(m_),n(n_),N(2*m+1),D(D_),a(a_),cnt(D+1),name(name_){kmax=1+(n*(n-1)/2-1)/(n+1);}
 bool add(int v){for(int u:chosen){int c=a[u][v];if(cnt[c]++==0)++distinct;}chosen.push_back(v);return distinct<=kmax;}
 void pop(){int v=chosen.back();chosen.pop_back();for(int u:chosen){int c=a[u][v];if(--cnt[c]==0)--distinct;}}
 bool feasible(){int k=chosen.size(),left=(n*(n-1)-k*(k-1))/2;int sum=0,big=0;for(int c=1;c<=D;++c)if(cnt[c]){int d=max(0,n+1-cnt[c]);sum+=d;big=max(big,d);}return sum-big<=left;}
 void dfs(int start){++nodes;int k=chosen.size();if(k==n){++leaves;vector<int> check(D+1);for(int i=0;i<n;++i)for(int j=0;j<i;++j)++check[a[chosen[i]][chosen[j]]];assert(check==cnt);int rare=0;for(int c=1;c<=D;++c)rare+=(check[c]>0&&check[c]<=n);if(rare<=1){++hits;cerr<<"HIT "<<name<<" n="<<n<<":";for(int v:chosen)cerr<<" "<<v;cerr<<" rare="<<rare<<"\n";}return;}
 for(int v=start;v<=N-(n-k);++v){bool ok=add(v);if(ok)dfs(v+1);pop();}}
 void run(){// Every subset with a ring point rotates to one of these two branches.
  add(0);dfs(1);pop();add(m);dfs(m+1);pop();
  cout<<name<<","<<n<<","<<D<<","<<nodes<<","<<leaves<<","<<hits<<"\n";
 }
};
int main(int argc,char**argv){ifstream f(argv[1]);int lo=stoi(argv[2]),hi=stoi(argv[3]);int m,phase,D;string ratio;cout<<"model,n,palette,nodes,leaves,counterexamples\n";while(f>>m>>phase>>ratio>>D){int N=2*m+1;vector<vector<int>> a(N,vector<int>(N));for(auto& row:a)for(auto& v:row)f>>v;for(int n=lo;n<=hi&&n<=N;++n){Search s(m,n,D,a,to_string(m)+"/"+to_string(phase)+"/"+ratio);s.run();}}}
