#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Cap=bitset<234>; using Av=bitset<78>;
vector<array<int,3>> points;
vector<int> triples,caps,pairs;
array<Cap,78> hits;
array<vector<int>,234> rows;
uint64_t nodes,cutGain,cutEmpty,cutBudget; int maxDepth;
vector<int> stack_, witness;
bool dfs(Cap uncovered,Av available,int budget){
 ++nodes; maxDepth=max(maxDepth,(int)stack_.size());
 if(uncovered.none()){witness=stack_;return true;}
 if(!budget){++cutBudget;return false;}
 int gains[78]={},hist[19]={};
 for(int i=0;i<78;i++)if(available[i]){gains[i]=(uncovered&hits[i]).count();++hist[gains[i]];}
 int bound=0,left=budget;
 for(int g=18;g>0&&left;--g){int m=min(hist[g],left);bound+=m*g;left-=m;}
 if(bound<(int)uncovered.count()){++cutGain;return false;}
 int best=7,weight=-1;vector<int> choices;
 for(int j=0;j<234;j++)if(uncovered[j]){
  vector<int> opts;int w=0;
  for(int i:rows[j])if(available[i]){opts.push_back(i);w+=gains[i];}
  if(opts.empty()){++cutEmpty;return false;}
  if((int)opts.size()<best||((int)opts.size()==best&&w>weight)){best=opts.size();weight=w;choices=opts;}
 }
 sort(choices.begin(),choices.end(),[&](int a,int b){return gains[a]!=gains[b]?gains[a]>gains[b]:a<b;});
 // A feasible set must select a first member of this row. Exclude earlier
 // alternatives only after testing their complete residual subproblem.
 for(int i:choices){available.reset(i);stack_.push_back(i);
  if(dfs(uncovered&~hits[i],available,budget-1))return true;
  stack_.pop_back();}
 return false;
}
int main(){
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)points.push_back({a,b,c});
 assert(points.size()==13);
 for(int m=0;m<(1<<13);m++){
  int k=__builtin_popcount((unsigned)m);
  if(k==2)pairs.push_back(m);
  if(k==3){vector<array<int,3>> q;for(int i=0;i<13;i++)if(m>>i&1)q.push_back(points[i]);
   auto a=q[0],b=q[1],c=q[2];
   int det=a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);
   if(det%3==0)triples.push_back(m);
  }
 }
 assert(triples.size()==52&&pairs.size()==78);int five=0;
 for(int m=0;m<(1<<13);m++){
  int k=__builtin_popcount((unsigned)m);if(k!=4&&k!=5)continue;
  bool hit=any_of(triples.begin(),triples.end(),[&](int e){return (m&e)==e;});
  if(k==4&&!hit)caps.push_back(m);
  if(k==5){assert(hit);++five;}
 }
 assert(caps.size()==234&&five==1287);
 for(int j=0;j<234;j++){for(int i=0;i<78;i++)if((caps[j]&pairs[i])==pairs[i]){rows[j].push_back(i);hits[i].set(j);}assert(rows[j].size()==6);}
 for(auto h:hits)assert(h.count()==18);
 cout<<"points="<<points.size()<<" collinear_triples="<<triples.size()<<" caps="<<caps.size()<<" five_sets="<<five<<"\n";
 for(int budget:{17,18}){
  nodes=cutGain=cutEmpty=cutBudget=0;maxDepth=0;stack_.clear();witness.clear();
  Cap u;u.set();Av a;a.set();bool ok=dfs(u,a,budget);
  cout<<"unrestricted budget="<<budget<<" nodes="<<nodes<<" gain_prunes="<<cutGain<<" empty_row_prunes="<<cutEmpty<<" budget_prunes="<<cutBudget<<" max_depth="<<maxDepth<<" feasible="<<ok<<"\n";
  if(ok){Cap covered;cout<<"pair_masks=";for(int i:witness){covered|=hits[i];cout<<pairs[i]<<",";}cout<<"\n";assert(covered.all()&&witness.size()<=(unsigned)budget);
   vector<int> extended=triples;for(int i:witness)extended.push_back(pairs[i]|(1<<13));
   int count=0;for(int m=0;m<(1<<14);m++)if(__builtin_popcount((unsigned)m)==5){assert(any_of(extended.begin(),extended.end(),[&](int e){return (m&e)==e;}));++count;}
   cout<<"extended_cover="<<extended.size()<<" five_sets="<<count<<"\n";
  }
  assert(ok==(budget==18));
 }
}
