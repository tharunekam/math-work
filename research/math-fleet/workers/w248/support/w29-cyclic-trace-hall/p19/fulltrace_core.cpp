#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;
struct Search {
 int p,delta,N; vector<array<int,4>> E; vector<int> trace,sz,ids; vector<vector<int>> buckets;
 vector<int> rmate,lmate,dist,src,q; int mod(int x){return (x%p+p)%p;} int key(int a,int b,int c,int d){return ((a*p+b)*p+c)*p+d;}
 Search(int p,int delta):p(p),delta(delta),ids(p*p*p*p,-1),buckets(p){
  vector<array<int,4>> mat;
  for(int a=0;a<p;a++)for(int b=0;b<p;b++)for(int c=0;c<p;c++)for(int d=0;d<p;d++)if(mod(a*d-b*c)==delta){int i=mat.size();ids[key(a,b,c,d)]=i;mat.push_back({a,b,c,d});trace.push_back(mod(a+d));buckets[trace.back()].push_back(i);}
  N=mat.size(); E.resize(N); for(int i=0;i<N;i++){auto [a,b,c,d]=mat[i];E[i]={i,ids[key(b,mod(-a),d,mod(-c))],ids[key(a,mod(a+b),c,mod(c+d))],ids[key(a,mod(b-a),c,mod(d-c))]};for(auto v:E[i]) assert(v>=0);}
  for(auto &b:buckets) sz.push_back(b.size());
 }
 bool dfs(int u,int last){for(int v:E[src[u]]){int w=rmate[v];if(w<0){if(dist[u]!=last)continue;}else if(dist[w]!=dist[u]+1||!dfs(w,last))continue;lmate[u]=v;rmate[v]=u;return true;}dist[u]=-1;return false;}
 unsigned obstruction=0;
 bool match(unsigned mask,int vol){src.clear();for(int t=0;t<p;t++)if(mask>>t&1)for(int v:buckets[t]){src.push_back(v);src.push_back(v);}int L=src.size();assert(L==2*vol);rmate.assign(N,-1);lmate.assign(L,-1);dist.resize(L);q.resize(L);int matched=0;
  while(matched<L){fill(dist.begin(),dist.end(),-1);int h=0,z=0,last=L;for(int u=0;u<L;u++)if(lmate[u]<0){dist[u]=0;q[z++]=u;}while(h<z){int u=q[h++];if(dist[u]>last)break;for(int v:E[src[u]]){int w=rmate[v];if(w<0)last=dist[u];else if(dist[w]<0&&dist[u]<last){dist[w]=dist[u]+1;q[z++]=w;}}}if(last==L){ // An alternating closure of one unmatched left copy is a Hall witness.
    int root=0;while(lmate[root]>=0)root++;vector<char> seenL(L),seenR(N);q[0]=root;seenL[root]=1;int h2=0,z2=1,nr=0;obstruction=0;
    while(h2<z2){int u=q[h2++];obstruction|=1u<<trace[src[u]];for(int v:E[src[u]])if(!seenR[v]){seenR[v]=1;nr++;int w=rmate[v];assert(w>=0);if(!seenL[w]){seenL[w]=1;q[z2++]=w;}}}assert(z2>nr);assert((obstruction&mask)==obstruction);return false; }int progress=0;for(int u=0;u<L;u++)if(lmate[u]<0&&dfs(u,last))progress++;assert(progress);matched+=progress;}
  return true;
 }
 void run(){unsigned M=1u<<p,all=M-1;vector<int> z(M),vol(M);vector<unsigned> sig(N);for(int i=0;i<N;i++)for(int v:E[i])sig[v]|=1u<<trace[i];for(unsigned s:sig)z[s]++;for(int t=0;t<p;t++)for(unsigned s=0;s<M;s++)if(s>>t&1)z[s]+=z[s^(1u<<t)];for(unsigned s=1;s<M;s++)vol[s]=vol[s&(s-1)]+sz[__builtin_ctz(s)];
  vector<char> banned(M);uint64_t tested=0,vr=0,mr=0,ok=0,skip=0;vector<unsigned> cores;
  auto ban=[&](unsigned c){if(banned[c])return;cores.push_back(c);unsigned free=all^c;for(unsigned sub=free;;sub=(sub-1)&free){banned[c|sub]=1;if(!sub)break;}};
  auto neg=[&](unsigned c){unsigned b=c&1;for(int t=1;t<p;t++)if(c>>t&1)b|=1u<<(p-t);return b;};unsigned witness=0;int best=0;int k=p;for(;k>=1;k--){for(unsigned s=1;s<M;s++)if(__builtin_popcount(s)==k){tested++;if(N-z[all^s]<2*vol[s]){vr++;continue;}if(banned[s]){mr++;skip++;continue;}if(!match(s,vol[s])){mr++;ban(obstruction);ban(neg(obstruction));continue;}ok++;if(vol[s]>best){best=vol[s];witness=s;}}cerr<<"k="<<k<<" tested="<<tested<<" directfails="<<(mr-skip)<<" skipped="<<skip<<" feasible="<<ok<<" cores="<<cores.size()<<endl;if(ok)break;}
  cout<<"{\"p\":"<<p<<",\"delta\":"<<delta<<",\"max_cardinality\":"<<k<<",\"max_volume_at_max_cardinality\":"<<best<<",\"tested\":"<<tested<<",\"volume_reject\":"<<vr<<",\"matching_reject\":"<<mr<<",\"feasible_at_max\":"<<ok<<",\"matching_calls_avoided\":"<<skip<<",\"hall_cores\":"<<cores.size()<<",\"witness\":[";bool first=true;for(int t=0;t<p;t++)if(witness>>t&1){if(!first)cout<<",";cout<<t;first=false;}cout<<"]}"<<endl;
 }
};
int main(int argc,char**argv){assert(argc==3);Search(atoi(argv[1]),atoi(argv[2])).run();}
