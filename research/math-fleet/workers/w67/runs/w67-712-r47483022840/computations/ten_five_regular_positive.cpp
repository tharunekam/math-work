#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
using namespace std;
using M=unsigned; using Row=vector<M>;
vector<M> masks(int n,int k){vector<M>v;for(M m=0;m<(1u<<n);m++)if(__builtin_popcount(m)==k)v.push_back(m);return v;}
bool covered(const Row& f,M q){for(M e:f)if((e&q)==e)return true;return false;}
array<int,10> deg(const Row&f){array<int,10>d{};for(auto e:f)for(int i=0;i<10;i++)d[i]+=e>>i&1;return d;}
int main(){
 auto pair7=masks(7,2),triple7=masks(7,3),five8=masks(8,5),pair8=masks(8,2),four8=masks(8,4);
 set<Row> seen; vector<Row> graphs;
 for(int a=0;a<21;a++)for(int b=a+1;b<21;b++)for(int c=b+1;c<21;c++)for(int d=c+1;d<21;d++){
  Row g{pair7[a],pair7[b],pair7[c],pair7[d]};if(seen.count(g))continue;graphs.push_back(g);
  array<int,7> p{0,1,2,3,4,5,6};do{Row q;for(auto e:g){M z=0;for(int i=0;i<7;i++)if(e>>i&1)z|=1u<<p[i];q.push_back(z);}sort(q.begin(),q.end());seen.insert(q);}while(next_permutation(p.begin(),p.end()));
 }
 cout<<"normalized four-edge links "<<graphs.size()<<" labelled "<<seen.size()<<endl;assert(seen.size()==5985);
 // Every 9-triple eight-point core has maximum degree exactly 4, from T(7)>=5 and the degree sum 27.
 vector<Row> cores;
 for(auto g:graphs){Row f;for(auto e:g)f.push_back((e<<1)|1);auto d=deg(f);vector<M> caps;for(auto q:five8)if(!covered(f,q))caps.push_back(q);size_t old=cores.size();
  auto dfs=[&](auto&& self,int start,int left)->void{if(!left){for(auto q:caps)if(!covered(f,q))return;cores.push_back(f);return;}for(int j=start;j<=35-left;j++){M e=triple7[j]<<1;bool ok=true;for(int i=1;i<8;i++)if((e>>i&1)&&d[i]>=4)ok=false;if(!ok)continue;f.push_back(e);for(int i=1;i<8;i++)d[i]+=e>>i&1;self(self,j+1,left-1);for(int i=1;i<8;i++)d[i]-=e>>i&1;f.pop_back();}};
  dfs(dfs,0,5);cout<<"link";for(auto e:g)cout<<" "<<e;cout<<" cores "<<cores.size()-old<<endl;
 }
 cout<<"all normalized cores "<<cores.size()<<endl;
 // Enumerate all five-edge links on 8 vertices with >=7 covered vertices. The unique common third point w is the only permitted isolated vertex.
 struct Link{Row es; M vertices; array<int,10>d; uint32_t bits;};vector<Link> links;
 for(int a=0;a<28;a++)for(int b=a+1;b<28;b++)for(int c=b+1;c<28;c++)for(int d=c+1;d<28;d++)for(int e=d+1;e<28;e++){
  Row r{pair8[a],pair8[b],pair8[c],pair8[d],pair8[e]};M v=0;for(auto p:r)v|=p;if(__builtin_popcount(v)<7)continue;links.push_back({r,v,deg(r),(1u<<a)|(1u<<b)|(1u<<c)|(1u<<d)|(1u<<e)});
 }
 cout<<"five-edge links with >=7 vertices "<<links.size()<<endl;
 // Precompute link hits on all 70 four-sets, then filter per core.
 struct Bits{uint64_t lo,hi;};vector<Bits> hits;for(auto &l:links){Bits h{};for(int i=0;i<70;i++)if(covered(l.es,four8[i])){if(i<64)h.lo|=1ull<<i;else h.hi|=1ull<<(i-64);}hits.push_back(h);}
 set<Row> terminals;uint64_t eligible=0,paired=0;auto five10=masks(10,5);
 for(auto &f:cores){auto d=deg(f);Bits cap{};uint32_t missing=0;for(int i=0;i<70;i++)if(!covered(f,four8[i])){if(i<64)cap.lo|=1ull<<i;else cap.hi|=1ull<<(i-64);}for(int i=0;i<28;i++)if(!covered(f,pair8[i])){bool found=false;for(auto e:f)if((e&pair8[i])==pair8[i])found=true;if(!found)missing|=1u<<i;}
  // Both links must hit every independent four-set on the core, regardless of common spoke.
  vector<int> A;for(int j=0;j<(int)links.size();j++){if((hits[j].lo&cap.lo)!=cap.lo||(hits[j].hi&cap.hi)!=cap.hi)continue;bool ok=true;for(int i=0;i<8;i++)if(d[i]+links[j].d[i]>5)ok=false; // other link must have degree >=1 except w (where the spoke adds 1)
  if(ok)A.push_back(j);}eligible+=A.size();
  for(int x:A)for(int y:A){if(y<x)continue;auto &a=links[x];auto &b=links[y];if(((a.bits|b.bits)&missing)!=missing)continue;int w=-1;bool ok=true;for(int i=0;i<8;i++){int q=d[i]+a.d[i]+b.d[i];if(q==5&&w<0)w=i;else if(q!=6){ok=false;break;}}if(!ok||w<0)continue;if((a.vertices|(1u<<w))!=255||(b.vertices|(1u<<w))!=255)continue;paired++;Row F=f;for(auto e:a.es)F.push_back(e|256);for(auto e:b.es)F.push_back(e|512);F.push_back(768|(1u<<w));bool good=true;for(auto q:five10)if(!covered(F,q)){good=false;break;}if(good){sort(F.begin(),F.end());assert(deg(F)==(array<int,10>{6,6,6,6,6,6,6,6,6,6}));terminals.insert(F);}}
 }
 cout<<"eligible links "<<eligible<<" paired "<<paired<<" terminal rows "<<terminals.size()<<endl;for(auto&f:terminals){cout<<"row";for(auto e:f)cout<<" "<<e;cout<<"\n";}
}
