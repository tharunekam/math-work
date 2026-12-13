#include <iostream>
#include <vector>
#include <cstdint>
#include <cassert>
using namespace std;
struct Edge {int j,a,b,c;};
int main(){
  int n,L,anchor; cin>>n>>L>>anchor; assert(n>=1 && n<=25);
  vector<vector<Edge>> adj(n); vector<int> count(L,0); vector<int> sign(n,0);
  int K=0;
  auto add=[&](int l){if(count[l]++==0)++K;};
  auto rem=[&](int l){assert(count[l]>0);if(--count[l]==0)--K;};
  add(anchor);
  for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){int a,b,c;cin>>a>>b>>c;
    adj[i].push_back({j,a,b,c});adj[j].push_back({i,a,b,c});add(b);add(c);}
  uint64_t total=1ULL<<(n-1),bestmask=0,ties=1;int best=K;
  for(uint64_t step=1;step<total;++step){int i=1+__builtin_ctzll(step);
    for(auto e:adj[i]){if(sign[i]==sign[e.j]){rem(e.b);rem(e.c);add(e.a);}
      else{rem(e.a);add(e.b);add(e.c);}}
    sign[i]^=1;
    if(K<best){best=K;ties=1;bestmask=(step^(step>>1))<<1;}
    else if(K==best)++ties;
  }
  cout<<best<<" "<<ties<<" "<<total<<" ";for(int i=0;i<n;++i)cout<<((bestmask>>i)&1);cout<<"\n";
}
