#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>
using namespace std;
using U=uint64_t;
int pc(U x){return __builtin_popcountll(x);}
int det(array<int,3>a,array<int,3>b,array<int,3>c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
int mod(int a){return (a%3+3)%3;}
vector<array<int,3>> pts;
vector<int> pg,extra,fives,pairs;
vector<U> fm;
vector<array<int,52>> group;
vector<int> rows;
vector<U> masks;
vector<vector<int>> choices;
vector<int> picked;
U nodes=0,leaves=0,bad=0;
int min_e;
// For a row-cover chosen so far, test whether replacing its triples by
// pair subsets saves at least three selections. Search the 78 pair choices.
bool compress(U u,int b,const vector<U>& covers){
 if(!u)return true;
 if(b<=0)return false;
 int j=__builtin_ctzll(u);
 for(U m:covers)if((m>>j&1)&&compress(u&~m,b-1,covers))return true;
 return false;
}
bool saves(){
 int n=picked.size();if(n<4)return false;
 vector<U> cov;
 for(int p:pairs){U m=0;for(int i=0;i<n;i++)if((p&extra[picked[i]])==p)m|=1ull<<i;if(m)cov.push_back(m);}
 sort(cov.begin(),cov.end());cov.erase(unique(cov.begin(),cov.end()),cov.end());
 vector<U> maximal;for(U m:cov){bool dom=false;for(U k:cov)if(m!=k&&(m&k)==m){dom=true;break;}if(!dom)maximal.push_back(m);}
 return compress((1ull<<n)-1,n-3,maximal);
}
// Branch only on an uncovered row. Every full solution contains such a
// branch. A successful compression of a subset survives adding more extras.
void dfs(U u,int b){
 ++nodes;
 if(!u){++leaves;min_e=min(min_e,(int)picked.size());if(!saves())++bad;return;}
 if(!b)return;
 int gain=0,j=-1,n=9999;
 for(U m:masks)gain=max(gain,pc(m&u));
 if(gain*b<pc(u))return;
 for(int i=0;i<(int)rows.size();i++)if(u>>i&1){if((int)choices[i].size()<n){n=choices[i].size();j=i;}}
 for(int i:choices[j]){picked.push_back(i);dfs(u&~masks[i],b-1);picked.pop_back();}
}
int main(){
 for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});
 for(int m=0;m<8192;m++){
  int k=pc(m);if(k==2)pairs.push_back(m);
  if(k==3){vector<array<int,3>> q;for(int i=0;i<13;i++)if(m>>i&1)q.push_back(pts[i]);(det(q[0],q[1],q[2])%3?extra:pg).push_back(m);}
  if(k==5)fives.push_back(m);
 }
 assert(pg.size()==52&&extra.size()==234&&fives.size()==1287&&pairs.size()==78);
 for(int f:fives){U m=0;for(int i=0;i<52;i++)if((f&pg[i])==pg[i])m|=1ull<<i;assert(m);fm.push_back(m);}
 // All ordered independent triples of normalized projective points,
 // with both possible relative scalings of the last two columns.
 for(auto a:pts)for(auto b:pts)for(auto c:pts)if(det(a,b,c)%3)for(int s=1;s<=2;s++)for(int t=1;t<=2;t++){
  array<int,13> perm{};for(int i=0;i<13;i++){
   array<int,3> q{};for(int k=0;k<3;k++)q[k]=mod(a[k]*pts[i][0]+s*b[k]*pts[i][1]+t*c[k]*pts[i][2]);
   int v=q[0]?q[0]:q[1]?q[1]:q[2];assert(v);for(int&x:q)x=mod(x*v);
   auto it=find(pts.begin(),pts.end(),q);assert(it!=pts.end());perm[i]=it-pts.begin();
  }
  array<int,52> g{};for(int i=0;i<52;i++){int m=0;for(int k=0;k<13;k++)if(pg[i]>>k&1)m|=1<<perm[k];auto it=find(pg.begin(),pg.end(),m);assert(it!=pg.end());g[i]=it-pg.begin();}group.push_back(g);
 }
 assert(group.size()==5616);set<U> seen;int reps=0,eligible=0;U totalNodes=0,totalLeaves=0,totalBad=0;
 for(int a=0;a<52;a++)for(int b=a+1;b<52;b++)for(int c=b+1;c<52;c++){
  U del=(1ull<<a)|(1ull<<b)|(1ull<<c);if(seen.count(del))continue;
  set<U> orb;for(auto g:group)orb.insert((1ull<<g[a])|(1ull<<g[b])|(1ull<<g[c]));for(U v:orb)assert(seen.insert(v).second);++reps;
  rows.clear();for(int i=0;i<1287;i++)if(!(fm[i]&~del))rows.push_back(fives[i]);assert(rows.size()<64);
  masks.assign(extra.size(),0);choices.assign(rows.size(),{});for(int i=0;i<(int)extra.size();i++)for(int j=0;j<(int)rows.size();j++)if((extra[i]&rows[j])==extra[i]){masks[i]|=1ull<<j;choices[j].push_back(i);}
  nodes=leaves=bad=0;min_e=100;dfs((1ull<<rows.size())-1,9);if(leaves)++eligible;totalNodes+=nodes;totalLeaves+=leaves;totalBad+=bad;
  cout<<"rep="<<a<<","<<b<<","<<c<<" orbit="<<orb.size()<<" rows="<<rows.size()<<" nodes="<<nodes<<" leaves="<<leaves<<" min="<<min_e<<" uncompressed="<<bad<<endl;
 }
 assert(seen.size()==22100);cout<<"group="<<group.size()<<" missing_triples="<<seen.size()<<" reps="<<reps<<" eligible="<<eligible<<" nodes="<<totalNodes<<" leaves="<<totalLeaves<<" uncompressed="<<totalBad<<endl;
}
