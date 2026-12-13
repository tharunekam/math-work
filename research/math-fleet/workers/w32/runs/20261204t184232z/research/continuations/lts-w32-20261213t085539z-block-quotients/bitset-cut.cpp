#include <iostream>
#include <vector>
#include <cstdint>
#include <cassert>
#include <algorithm>
using namespace std;
using U=uint64_t;
struct Pair{int i,j,a,b,c;};
int main(){
 int n,L,anchor;cin>>n>>L>>anchor;assert(n>=7&&n<=25);
 vector<Pair> pairs;
 for(int i=0;i<n;++i)for(int j=i+1;j<n;++j){int a,b,c;cin>>a>>b>>c;pairs.push_back({i,j,a,b,c});}
 int bits=1;while((1<<bits)<=L)++bits;
 U total=1ULL<<(n-1),bestmask=0,ties=0;int best=L+1;
 vector<U> s(n),present(L),planes(bits);
 for(U base=0;base<total;base+=64){
  s[0]=0;
  for(int i=1;i<n;++i){int k=i-1;U x=0;if(k<6){for(int j=0;j<64;++j)if((j>>k)&1)x|=1ULL<<j;}else if((base>>k)&1)x=~0ULL;s[i]=x;}
  fill(present.begin(),present.end(),0);present[anchor]=~0ULL;
  for(auto p:pairs){U opp=s[p.i]^s[p.j];present[p.a]|=opp;present[p.b]|=~opp;present[p.c]|=~opp;}
  fill(planes.begin(),planes.end(),0);
  for(U x:present){for(int b=0;x&&b<bits;++b){U carry=planes[b]&x;planes[b]^=x;x=carry;}assert(!x);}
  U cand=~0ULL;int m=0;
  for(int b=bits-1;b>=0;--b){U zero=cand&~planes[b];if(zero)cand=zero;else{cand&=planes[b];m|=1<<b;}}
  assert(cand);
  if(m<best){best=m;ties=0;bestmask=(base+__builtin_ctzll(cand))<<1;}
  if(m==best)ties+=__builtin_popcountll(cand);
 }
 cout<<best<<" "<<ties<<" "<<total<<" ";for(int i=0;i<n;++i)cout<<((bestmask>>i)&1);cout<<"\n";
}
