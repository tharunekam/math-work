#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using B=bitset<234>;
vector<array<int,3>> pts; vector<int> pairs,pg,nonpg,caps,fives;
array<B,78> hits;
uint64_t nodes=0; int deepest=0; vector<int> chosen,witness;
// Once an edge would exceed the remaining overlap budget, adding other
// edges cannot make it feasible again. Every surviving combination is tested.
bool dfs(const B &covered,const vector<int>& available,int need,int loss){
 ++nodes;deepest=max(deepest,(int)chosen.size());
 if(need==0){witness=chosen;return true;}
 if((int)available.size()<need)return false;
 for(size_t j=0;j+need<=available.size();++j){
  int e=available[j], cost=(covered&hits[e]).count();if(cost>loss)continue;
  B next=covered|hits[e]; vector<int> rest;
  for(size_t k=j+1;k<available.size();++k){int f=available[k];if((int)(next&hits[f]).count()<=loss-cost)rest.push_back(f);}
  chosen.push_back(e);if(dfs(next,rest,need-1,loss-cost))return true;chosen.pop_back();
 }
 return false;
}
int main(){
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});
 for(int m=0;m<8192;m++){
  int k=__builtin_popcount((unsigned)m);if(k==2)pairs.push_back(m);
  if(k==3){vector<array<int,3>> q;for(int i=0;i<13;i++)if(m>>i&1)q.push_back(pts[i]);auto a=q[0],b=q[1],c=q[2];int det=a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);(det%3?nonpg:pg).push_back(m);}
  if(k==4)caps.push_back(m);
  if(k==5)fives.push_back(m);
 }
 caps.erase(remove_if(caps.begin(),caps.end(),[](int m){return any_of(pg.begin(),pg.end(),[&](int t){return (m&t)==t;});}),caps.end());
 assert(pts.size()==13&&pairs.size()==78&&pg.size()==52&&nonpg.size()==234&&caps.size()==234);
 for(int i=0;i<78;i++){for(int j=0;j<234;j++)if((pairs[i]&caps[j])==pairs[i])hits[i].set(j);assert(hits[i].count()==18);}
 for(int t:nonpg){int n=0;for(int c:caps)n+=(t&c)==t;assert(n==4);}
 // Independent finite verification of all 52 possible missing triples, no symmetry needed here.
 for(int missing:pg){vector<int> rows;for(int q:fives)if((q&missing)==missing&&!any_of(pg.begin(),pg.end(),[&](int t){return t!=missing&&(q&t)==t;}))rows.push_back(q);assert(rows.size()==9);
  // Connect rows if they can be covered by the same additional noncollinear triple.
  array<int,9> adj{};int maxgain=0;for(int t:nonpg){int mask=0;for(int j=0;j<9;j++)if((rows[j]&t)==t)mask|=1<<j;maxgain=max(maxgain,__builtin_popcount((unsigned)mask));for(int j=0;j<9;j++)if(mask>>j&1)adj[j]|=mask;}
  assert(maxgain==2);int unseen=511,components=0;while(unseen){int comp=unseen&-unseen;for(int k=0;k<9;k++)for(int j=0;j<9;j++)if(comp>>j&1)comp|=adj[j];assert(__builtin_popcount((unsigned)comp)==3);unseen&=~comp;++components;}assert(components==3);
 }
 cout<<"missing_triples=52 residual_five_sets_each=9 components_each=3 component_size=3 max_extra_gain=2 extra_minimum=6 caps=234 pair_gain=18 old_extra_gain=4\n"<<flush;
 // Unrestricted search, including every possible first pair.
 vector<int> avail;for(int i=0;i<78;i++)avail.push_back(i);
 bool ok=dfs(B{},avail,12,6);
 cout<<"target_pairs=12 loss_budget=6 nodes="<<nodes<<" deepest="<<deepest<<" feasible="<<ok<<"\n";
 if(ok){for(int i:witness)cout<<pairs[i]<<",";cout<<"\n";}
 assert(!ok);
}
