#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
struct Rel{uint32_t r;vector<uint32_t> faces;};
int n;vector<vector<int>> dets;vector<uint32_t> incompatible;vector<Rel> rels;
vector<uint32_t> survivors;uint64_t visited=0,primitive=0;
int rank_rel(uint32_t m){uint32_t b[32]={};int rank=0;
  for(auto &rel:rels){bool fits=false;for(auto f:rel.faces)if(!(f&~m)){fits=true;break;}if(!fits)continue;uint32_t r=rel.r;while(r){int i=31-__builtin_clz(r);if(b[i])r^=b[i];else{b[i]=r;rank++;break;}}}return rank;}
void dfs(uint32_t m,uint32_t left,int g){visited++;if(g==1){primitive++;if(rank_rel(m)==__builtin_popcount(m)-2)survivors.push_back(m);}
  while(left){int i=__builtin_ctz(left);left&=left-1;int gg=g;for(uint32_t t=m;t;t&=t-1)gg=gcd(gg,dets[i][__builtin_ctz(t)]);dfs(m|(1U<<i),left&~incompatible[i],gg);}}
int main(){int nr;cin>>n>>nr;dets.assign(n,vector<int>(n));incompatible.assign(n,0);for(int i=0;i<n;i++)for(int j=0;j<n;j++){cin>>dets[i][j];if(dets[i][j]==1)incompatible[i]|=1U<<j;}
 for(int i=0;i<nr;i++){Rel r;int nf;cin>>r.r>>nf;for(int j=0;j<nf;j++){uint32_t f;cin>>f;r.faces.push_back(f);}rels.push_back(r);}
 dfs(0,(1U<<n)-1,0);sort(survivors.begin(),survivors.end());cout<<visited<<" "<<primitive<<" "<<survivors.size()<<"\n";for(auto m:survivors)cout<<m<<"\n";}
