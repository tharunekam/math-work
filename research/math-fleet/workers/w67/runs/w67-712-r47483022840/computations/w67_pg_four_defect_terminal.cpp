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
vector<int> pairs,caps,chosen; vector<U> rawmask; vector<vector<int>> rawchoices;
U leafCount=0,leafBad=0,enumNodes=0,capNodes=0,capSolutions=0; int minE=100;
bool compress(U u,int b,const vector<U>& cov){if(!u)return true;if(b<=0)return false;int j=__builtin_ctzll(u);for(U m:cov)if((m>>j&1)&&compress(u&~m,b-1,cov))return true;return false;}
bool saves(){int n=chosen.size();if(n<5)return false;vector<U> cov;for(int p:pairs){U m=0;for(int i=0;i<n;i++)if((p&extra[chosen[i]])==p)m|=1ull<<i;if(m)cov.push_back(m);}sort(cov.begin(),cov.end());cov.erase(unique(cov.begin(),cov.end()),cov.end());vector<U> maximal;for(U m:cov){bool dom=false;for(U k:cov)if(m!=k&&(m&k)==m){dom=true;break;}if(!dom)maximal.push_back(m);}return compress((1ull<<n)-1,n-4,maximal);}
// Only use for full ten-triple leaves: no further extra triples are allowed.
bool capdfs(const vector<int>& u,int b){++capNodes;if(u.empty())return true;if(b<=0)return false;int maxgain=0;for(int p:pairs){int g=0;for(int c:u)g+=(p&c)==p;maxgain=max(maxgain,g);}if(maxgain*b<(int)u.size())return false;int c=u[0];for(int p:pairs)if((p&c)==p){vector<int> v;for(int t:u)if((p&t)!=p)v.push_back(t);if(capdfs(v,b-1))return true;}return false;}
void enumerate(U u,int b){++enumNodes;if(!u){++leafCount;minE=min(minE,(int)chosen.size());if(saves())return;++leafBad;if(chosen.size()!=10){cout<<"short uncompressed leaf="<<chosen.size()<<endl;return;}vector<int> residual;for(int c:caps){bool hit=false;for(int e:chosen)if((extra[e]&c)==extra[e]){hit=true;break;}if(!hit)residual.push_back(c);}if(capdfs(residual,11))++capSolutions;return;}if(b<=0)return;witness.clear();if(!dfs(u,b))return;int j=-1,n=999;for(int i=0;i<(int)rows.size();i++)if((u>>i&1)&&(int)rawchoices[i].size()<n){n=rawchoices[i].size();j=i;}for(int e:rawchoices[j]){chosen.push_back(e);enumerate(u&~rawmask[e],b-1);chosen.pop_back();}}
int main(){
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});
 for(int m=0;m<8192;m++){int k=pc(m);if(k==2)pairs.push_back(m);if(k==3){vector<array<int,3>> q;for(int i=0;i<13;i++)if(m>>i&1)q.push_back(pts[i]);(det(q[0],q[1],q[2])%3?extra:pg).push_back(m);}if(k==5)fives.push_back(m);}
 assert(pg.size()==52&&extra.size()==234&&fives.size()==1287);for(int m=0;m<8192;m++)if(pc(m)==4){bool cap=true;for(int e:pg)if((m&e)==e){cap=false;break;}if(cap)caps.push_back(m);}assert(caps.size()==234&&pairs.size()==78);
 for(int f:fives){U m=0;for(int i=0;i<52;i++)if((f&pg[i])==pg[i])m|=1ull<<i;assert(m);fm.push_back(m);}
 for(auto a:pts)for(auto b:pts)for(auto c:pts)if(det(a,b,c)%3)for(int s=1;s<=2;s++)for(int t=1;t<=2;t++){
  array<int,13> perm{};for(int i=0;i<13;i++){array<int,3> q{};for(int k=0;k<3;k++)q[k]=mod(a[k]*pts[i][0]+s*b[k]*pts[i][1]+t*c[k]*pts[i][2]);int v=q[0]?q[0]:q[1]?q[1]:q[2];assert(v);for(int&x:q)x=mod(x*v);auto it=find(pts.begin(),pts.end(),q);assert(it!=pts.end());perm[i]=it-pts.begin();}
  set<int> permset(perm.begin(),perm.end());assert(permset.size()==13);
  array<int,52> g{};for(int i=0;i<52;i++){int m=0;for(int k=0;k<13;k++)if(pg[i]>>k&1)m|=1<<perm[k];auto it=find(pg.begin(),pg.end(),m);assert(it!=pg.end());g[i]=it-pg.begin();}group.push_back(g);
 }
 assert(group.size()==5616);set<U> seen;int reps=0,eligible=0;U totalNodes=0;
 for(int a=0;a<52;a++)for(int b=a+1;b<52;b++)for(int c=b+1;c<52;c++)for(int d=c+1;d<52;d++){
  if(a!=0||b!=1||c!=4||d!=5)continue;
  U del=(1ull<<a)|(1ull<<b)|(1ull<<c)|(1ull<<d);if(seen.count(del))continue;
  set<U> orb;for(auto g:group)orb.insert((1ull<<g[a])|(1ull<<g[b])|(1ull<<g[c])|(1ull<<g[d]));for(U v:orb)assert(seen.insert(v).second);++reps;
  rows.clear();for(int i=0;i<1287;i++)if(!(fm[i]&~del))rows.push_back(fives[i]);assert(rows.size()<64);
  vector<U> raw;for(int e:extra){U m=0;for(int j=0;j<(int)rows.size();j++)if((e&rows[j])==e)m|=1ull<<j;if(m)raw.push_back(m);}
  sort(raw.begin(),raw.end());raw.erase(unique(raw.begin(),raw.end()),raw.end());masks.clear();for(U m:raw){bool dom=false;for(U k:raw)if(m!=k&&(m&k)==m){dom=true;break;}if(!dom)masks.push_back(m);}
  choices.assign(rows.size(),{});for(U m:masks)for(int j=0;j<(int)rows.size();j++)if(m>>j&1)choices[j].push_back(m);
  nodes=0;failed.clear();witness.clear();U full=(1ull<<rows.size())-1;bool ok=dfs(full,10);if(ok){++eligible;U cover=0;for(U m:witness){assert(find(raw.begin(),raw.end(),m)!=raw.end());cover|=m;}assert(cover==full&&witness.size()<=10);}totalNodes+=nodes;
  cout<<"rep="<<a<<","<<b<<","<<c<<","<<d<<" orbit="<<orb.size()<<" rows="<<rows.size()<<" masks="<<masks.size()<<" nodes="<<nodes<<" feasible10="<<ok<<" witness_size="<<witness.size()<<endl;
 }
 assert(seen.size()==702);rawmask.assign(extra.size(),0);rawchoices.assign(rows.size(),{});for(int e=0;e<(int)extra.size();e++)for(int j=0;j<(int)rows.size();j++)if((extra[e]&rows[j])==extra[e]){rawmask[e]|=1ull<<j;rawchoices[j].push_back(e);}enumerate((1ull<<rows.size())-1,10);cout<<"enum_nodes="<<enumNodes<<" leaves="<<leafCount<<" min_e="<<minE<<" uncompressed="<<leafBad<<" cap_nodes="<<capNodes<<" cap_solutions="<<capSolutions<<endl;cout<<"group="<<group.size()<<" missing_quadruples="<<seen.size()<<" reps="<<reps<<" eligible="<<eligible<<" nodes="<<totalNodes<<endl;
}
