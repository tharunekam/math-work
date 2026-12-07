#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
using B=uint32_t;
int plus3(int x,int y){int r=0;for(int w:{1,3,9})r+=w*((x/w+y/w)%3);return r;}
int minus3(int x){return plus3(x,x);} int ray(int x){return min(x,minus3(x));}
int pop(B x){return __builtin_popcount(x);}
struct Set {int m,slot; B points;};
struct Search {
 int medium,cl,lab[9];B T;array<B,7>A;array<B,5>F;array<B,3>pairs,remaining;B common;
 array<vector<Set>,30> opts;array<B,30> chosen{};array<B,9> lightUsed{};vector<B> required;uint64_t nodes=0,budget=1000000;bool cut=false,positive=false;vector<B> secants;
 void build(){
  required.insert(required.end(),A.begin(),A.end());required.insert(required.end(),F.begin(),F.end());required.push_back(common);required.insert(required.end(),pairs.begin(),pairs.end());
  for(int m=0;m<3;m++){remaining[m]=T^pairs[m];for(int s=0;s<10;s++){
    vector<B> v;
    for(int x=0;x<27;x++)if(remaining[m]>>x&1)for(int y=x+1;y<27;y++)if(remaining[m]>>y&1){B b=(1u<<x)|(1u<<y);int d=ray(plus3(y,minus3(x)));
      if(s==0){int z=minus3(plus3(x,y));if(z<y||!(remaining[m]>>z&1))continue;b|=1u<<z;}else if(d!=lab[s-1])continue;
      bool ok=true;for(B b2:required)if(pop(b&b2)>1){ok=false;break;}
      if(ok)opts[m*10+s].push_back({m,s,b});
    }
  }}
 }
 bool legal(const Set& o){if((remaining[o.m]&o.points)!=o.points)return false;if(o.slot&&(lightUsed[o.slot-1]&o.points))return false;
  for(B p:secants)if(pop(o.points&p)>1)return false;return true;}
 void dfs(int depth){
  if(++nodes>budget){cut=true;return;}if(depth==30){positive=true;return;}
  int best=100000;vector<const Set*> choices;
  for(int s=0;s<30;s++)if(!chosen[s]){vector<const Set*> cur;for(const auto& opt:opts[s])if(legal(opt)){cur.push_back(&opt);if((int)cur.size()>=best)break;}
    if(cur.empty())return;if((int)cur.size()<best){best=cur.size();choices=move(cur);} }
  for(auto* o:choices){int id=o->m*10+o->slot;chosen[id]=o->points;remaining[o->m]^=o->points;secants.push_back(o->points);if(o->slot)lightUsed[o->slot-1]^=o->points;
    dfs(depth+1);if(positive)return;if(o->slot)lightUsed[o->slot-1]^=o->points;secants.pop_back();remaining[o->m]^=o->points;chosen[id]=0;if(cut)return;
  }
 }
};
int main(int argc,char**argv){int n=0,lo=argc>1?atoi(argv[1]):0,hi=argc>2?atoi(argv[2]):10000;while(true){Search q;if(!(cin>>q.medium>>q.cl>>q.T))break;for(auto&x:q.A)cin>>x;for(auto&x:q.F)cin>>x;cin>>q.common;for(auto&x:q.pairs)cin>>x;for(auto&x:q.lab)cin>>x;if(n<lo||n>=hi){n++;continue;}q.budget=argc>3?strtoull(argv[3],nullptr,10):1000000;q.build();q.dfs(0);cout<<n++<<' '<<q.medium<<' '<<q.cl<<' '<<q.nodes<<' '<<(q.positive?"witness":q.cut?"open":"excluded");if(q.positive)for(auto b:q.chosen)cout<<' '<<b;cout<<endl;}}
