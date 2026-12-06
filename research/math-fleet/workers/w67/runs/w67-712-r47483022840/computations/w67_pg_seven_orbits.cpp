#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <set>
#include <vector>
#include <algorithm>
using namespace std; using U=uint64_t; using V=array<int,3>;
int mod(int x){return (x%3+3)%3;}
int det(V a,V b,V c){return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0]);}
int main(){vector<V> pts;vector<int> pg;for(int a=0;a<3;a++)for(int b=0;b<3;b++)for(int c=0;c<3;c++)if((a?a:b?b:c)==1)pts.push_back({a,b,c});assert(pts.size()==13);for(int m=0;m<8192;m++)if(__builtin_popcount(m)==3){vector<V> q;for(int i=0;i<13;i++)if(m>>i&1)q.push_back(pts[i]);if(!mod(det(q[0],q[1],q[2])))pg.push_back(m);}assert(pg.size()==52);
// Exact ordering and orbit seeds from the completed six-defect screen.
vector<U> seeds={119,16439,278579,540723};set<U> allowed;vector<set<U>> orbits(seeds.size());int group=0;vector<array<int,52>> maps;
for(V a:pts)for(V b:pts)for(V c:pts)if(mod(det(a,b,c)))for(int s=1;s<=2;s++)for(int t=1;t<=2;t++){array<int,13> perm{};for(int i=0;i<13;i++){V q{};for(int k=0;k<3;k++)q[k]=mod(a[k]*pts[i][0]+s*b[k]*pts[i][1]+t*c[k]*pts[i][2]);int v=q[0]?q[0]:q[1]?q[1]:q[2];assert(v);for(int &x:q)x=mod(x*v);auto it=find(pts.begin(),pts.end(),q);assert(it!=pts.end());perm[i]=it-pts.begin();}assert(set<int>(perm.begin(),perm.end()).size()==13);array<int,52> g{};for(int i=0;i<52;i++){int m=0;for(int k=0;k<13;k++)if(pg[i]>>k&1)m|=1<<perm[k];auto it=find(pg.begin(),pg.end(),m);assert(it!=pg.end());g[i]=it-pg.begin();}assert(set<int>(g.begin(),g.end()).size()==52);++group;maps.push_back(g);for(size_t j=0;j<seeds.size();j++){U y=0;for(int i=0;i<52;i++)if(seeds[j]>>i&1)y|=U(1)<<g[i];orbits[j].insert(y);}}
assert(group==5616);for(size_t j=0;j<seeds.size();j++){cout<<"seed="<<seeds[j]<<" orbit="<<orbits[j].size()<<'\n';for(U y:orbits[j])assert(allowed.insert(y).second);}assert(allowed.size()==4290);
// If a seven-defect set is coverable by twelve extras, every six-subset
// is coverable by the same extras. Exhaust all extensions of all allowed
// labelled six-sets. No canonicalization of seven-sets is needed.
set<U> extensions, survivors;uint64_t attempts=0;for(U x:allowed)for(int i=0;i<52;i++)if(!(x>>i&1)){++attempts;extensions.insert(x|(U(1)<<i));}for(U x:extensions){assert(__builtin_popcountll(x)==7);bool ok=true;for(int i=0;i<52;i++)if(x>>i&1)if(!allowed.count(x^(U(1)<<i))){ok=false;break;}if(ok)survivors.insert(x);}set<U> seen;for(U x:survivors)if(!seen.count(x)){set<U> orbit;for(auto &g:maps){U y=0;for(int i=0;i<52;i++)if(x>>i&1)y|=U(1)<<g[i];assert(survivors.count(y));orbit.insert(y);}for(U y:orbit)assert(seen.insert(y).second);cout<<"representative="<<x<<" orbit="<<orbit.size()<<'\n';}assert(seen==survivors);cout<<"group="<<group<<" allowed_six="<<allowed.size()<<" attempts="<<attempts<<" distinct_seven="<<extensions.size()<<" survivors="<<survivors.size()<<'\n';}
