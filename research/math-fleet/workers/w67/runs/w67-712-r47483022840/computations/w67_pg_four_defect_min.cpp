#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std; using U=uint64_t;
int pc(U x){return __builtin_popcountll(x);}
int det(array<int,3>a,array<int,3>b,array<int,3>c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
int mod(int a){return (a%3+3)%3;}
vector<array<int,3>> pts; vector<int> pg,extra,fives,rows; vector<U> fm,masks,witness; vector<array<int,52>> group; vector<vector<U>> choices; unordered_map<U,int> failed; U nodes=0;
// Existence only: inclusion-maximal coverage masks suffice. Memoize only
// exhausted residual states, with the largest exhausted budget.
bool dfs(U u,int b){
 ++nodes; if(!u)return true; if(b<=0)return false;
 auto it=failed.find(u);if(it!=failed.end()&&it->second>=b)return false;
 int gain=0,j=-1,n=9999; for(U m:masks)gain=max(gain,pc(m&u));
 if(gain*b>=pc(u)){
  for(int i=0;i<(int)rows.size();i++)if(u>>i&1){if((int)choices[i].size()<n){n=choices[i].size();j=i;}}
  auto opts=choices[j];sort(opts.begin(),opts.end(),[&](U a,U c){return pc(a&u)>pc(c&u);});
  for(U m:opts){witness.push_back(m);if(dfs(u&~m,b-1))return true;witness.pop_back();}
 }
 auto q=failed.find(u);if(q==failed.end())failed.emplace(u,b);else q->second=max(q->second,b);return false;
}
int main(){
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});
 for(int m=0;m<8192;m++){int k=pc(m);if(k==3){vector<array<int,3>> q;for(int i=0;i<13;i++)if(m>>i&1)q.push_back(pts[i]);(det(q[0],q[1],q[2])%3?extra:pg).push_back(m);}if(k==5)fives.push_back(m);}
 assert(pg.size()==52&&extra.size()==234&&fives.size()==1287);
 for(int f:fives){U m=0;for(int i=0;i<52;i++)if((f&pg[i])==pg[i])m|=1ull<<i;assert(m);fm.push_back(m);}
 for(auto a:pts)for(auto b:pts)for(auto c:pts)if(det(a,b,c)%3)for(int s=1;s<=2;s++)for(int t=1;t<=2;t++){
  array<int,13> perm{};for(int i=0;i<13;i++){array<int,3> q{};for(int k=0;k<3;k++)q[k]=mod(a[k]*pts[i][0]+s*b[k]*pts[i][1]+t*c[k]*pts[i][2]);int v=q[0]?q[0]:q[1]?q[1]:q[2];assert(v);for(int&x:q)x=mod(x*v);auto it=find(pts.begin(),pts.end(),q);assert(it!=pts.end());perm[i]=it-pts.begin();}
  set<int> permset(perm.begin(),perm.end());assert(permset.size()==13);
  array<int,52> g{};for(int i=0;i<52;i++){int m=0;for(int k=0;k<13;k++)if(pg[i]>>k&1)m|=1<<perm[k];auto it=find(pg.begin(),pg.end(),m);assert(it!=pg.end());g[i]=it-pg.begin();}group.push_back(g);
 }
 assert(group.size()==5616);set<U> seen;int reps=0,eligible=0;U totalNodes=0;
 for(int a=0;a<52;a++)for(int b=a+1;b<52;b++)for(int c=b+1;c<52;c++)for(int d=c+1;d<52;d++){
  U del=(1ull<<a)|(1ull<<b)|(1ull<<c)|(1ull<<d);if(seen.count(del))continue;
  set<U> orb;for(auto g:group)orb.insert((1ull<<g[a])|(1ull<<g[b])|(1ull<<g[c])|(1ull<<g[d]));for(U v:orb)assert(seen.insert(v).second);++reps;
  rows.clear();for(int i=0;i<1287;i++)if(!(fm[i]&~del))rows.push_back(fives[i]);assert(rows.size()<64);
  vector<U> raw;for(int e:extra){U m=0;for(int j=0;j<(int)rows.size();j++)if((e&rows[j])==e)m|=1ull<<j;if(m)raw.push_back(m);}
  sort(raw.begin(),raw.end());raw.erase(unique(raw.begin(),raw.end()),raw.end());masks.clear();for(U m:raw){bool dom=false;for(U k:raw)if(m!=k&&(m&k)==m){dom=true;break;}if(!dom)masks.push_back(m);}
  choices.assign(rows.size(),{});for(U m:masks)for(int j=0;j<(int)rows.size();j++)if(m>>j&1)choices[j].push_back(m);
  nodes=0;failed.clear();witness.clear();U full=(1ull<<rows.size())-1;bool ok=dfs(full,10);if(ok){++eligible;U cover=0;for(U m:witness){assert(find(raw.begin(),raw.end(),m)!=raw.end());cover|=m;}assert(cover==full&&witness.size()<=10);}totalNodes+=nodes;
  cout<<"rep="<<a<<","<<b<<","<<c<<","<<d<<" orbit="<<orb.size()<<" rows="<<rows.size()<<" masks="<<masks.size()<<" nodes="<<nodes<<" feasible10="<<ok<<" witness_size="<<witness.size()<<endl;
 }
 assert(seen.size()==270725);cout<<"group="<<group.size()<<" missing_quadruples="<<seen.size()<<" reps="<<reps<<" eligible="<<eligible<<" nodes="<<totalNodes<<endl;
}
