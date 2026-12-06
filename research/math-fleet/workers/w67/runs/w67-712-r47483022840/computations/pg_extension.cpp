#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using Caps=bitset<234>; using Pairs=bitset<78>;
vector<array<int,3>> points;
vector<int> triples, caps, pairs;
array<Caps,78> hits;
array<vector<int>,234> rows;
uint64_t nodes=0; int maxdepth=0;
vector<int> chosen, witness;
bool search(Caps b, Pairs av, int rem,int depth){
 ++nodes; maxdepth=max(maxdepth,depth);
 if(b.none()){witness=chosen; return true;}
 if(rem==0)return false;
 int gs[78]={}; int histogram[19]={};
 for(int i=0;i<78;i++)if(av[i]){gs[i]=(b&hits[i]).count();++histogram[gs[i]];}
 int sum=0,left=rem;for(int g=18;g>0&&left;--g){int t=min(left,histogram[g]);sum+=g*t;left-=t;}
 if(sum<(int)b.count())return false;
 vector<int> best; int bestn=7,bestg=-1;
 for(int q=0;q<234;q++)if(b[q]){
   vector<int> opt;int gain=0;for(int i:rows[q])if(av[i]){opt.push_back(i);gain+=gs[i];}
   if(opt.empty())return false;
   if((int)opt.size()<bestn||((int)opt.size()==bestn&&gain>bestg)){best=opt;bestn=opt.size();bestg=gain;}
 }
 sort(best.begin(),best.end(),[&](int x,int y){return gs[x]!=gs[y]?gs[x]>gs[y]:x<y;});
 for(int i:best){av.reset(i);chosen.push_back(i);if(search(b&~hits[i],av,rem-1,depth+1))return true;chosen.pop_back();}
 return false;
}
int main(int argc,char**argv){
 int budget=argc>1?stoi(argv[1]):16;
 for(int x=0;x<3;x++)for(int y=0;y<3;y++)for(int z=0;z<3;z++)if((x?x:y?y:z)==1)points.push_back({x,y,z});
 assert(points.size()==13);
 for(auto l:points){int mask=0;for(int i=0;i<13;i++){auto p=points[i];if((l[0]*p[0]+l[1]*p[1]+l[2]*p[2])%3==0)mask|=1<<i;}assert(__builtin_popcount((unsigned)mask)==4);for(int i=0;i<13;i++)if(mask>>i&1)triples.push_back(mask^(1<<i));}
 sort(triples.begin(),triples.end());triples.erase(unique(triples.begin(),triples.end()),triples.end());assert(triples.size()==52);
 for(int m=0;m<8192;m++){
 int k=__builtin_popcount((unsigned)m);if(k==2)pairs.push_back(m);
 if(k==4||k==5){bool hit=false;for(int t:triples)if((m&t)==t){hit=true;break;}if(k==4&&!hit)caps.push_back(m);if(k==5)assert(hit);}}
 assert(caps.size()==234&&pairs.size()==78);
 for(int j=0;j<234;j++){for(int i=0;i<78;i++)if((caps[j]&pairs[i])==pairs[i]){hits[i].set(j);rows[j].push_back(i);}assert(rows[j].size()==6);}
 for(auto h:hits)assert(h.count()==18);
 // PGL(3,3) is transitive on unordered pairs: choose nonzero representatives of each pair,
 // extend the independent vectors to bases, and map the first basis to the second.
 // A transversal is nonempty, so it can be moved to contain pair 0.
 Caps b; b.set();Pairs av;av.set();av.reset(0);chosen={0};
 bool ok=search(b&~hits[0],av,budget-1,1);
 cout<<"budget="<<budget<<" nodes="<<nodes<<" maxdepth="<<maxdepth<<" feasible="<<ok<<"\n";
 if(ok){Caps covered;cout<<"pair_masks=";for(int i:witness){covered|=hits[i];cout<<pairs[i]<<",";}cout<<"\n";assert(covered.all()&&(int)witness.size()<=budget);}
}
