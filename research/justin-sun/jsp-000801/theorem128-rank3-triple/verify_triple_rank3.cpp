// Independent implementation: explicit 3-tuples, last-pivot quotient, direct
// relation-support masks and include/exclude search. No scalar encoding.
#include <algorithm>
#include <array>
#include <bitset>
#include <cassert>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <unordered_map>
#include <vector>
using namespace std;
using Q=array<int,4>;using V=array<int,3>;using S=array<int,6>;using B=bitset<182>;
constexpr unsigned FULL=(1u<<15)-1;
V add(V x,V y,int s=1){for(int i=0;i<3;i++)x[i]+=s*y[i];return x;}
V neg(V x){for(int& a:x)a=-a;return x;}
V proj(V x){return min(x,neg(x));}
V primitive(V x){int g=0;for(int a:x)g=gcd(g,abs(a));if(g)for(int &a:x)a/=g;return proj(x);}
Q qnorm(Q x){int g=0;for(int a:x)g=gcd(g,abs(a));if(g)for(int&a:x)a=abs(a)/g;sort(x.begin()+1,x.end());return x;}
V quotient(Q q,Q x){int p=3;while(!q[p])--p;V v{};int j=0;for(int i=0;i<4;i++)if(i!=p)v[j++]=q[p]*x[i]-q[i]*x[p];return v;}
Q collapse(S x){return {x[0]+3*x[1]+5*x[2],x[3],x[4],x[5]};}
struct Hash{size_t operator()(V x)const{size_t h=0;for(int v:x)h=h*1000003+hash<int>{}(v);return h;}};
using Map=unordered_map<V,unsigned,Hash>;
unsigned get(const Map&m,V v){auto it=m.find(v);return it==m.end()?0:it->second;}
struct Case{vector<V> values;vector<B> edges;vector<vector<B>> banned;vector<int> picked;long long calls=0;};
// Greedy independent-set partition. Each clique has at most one per class.
int color_bound(const Case& c,B p){int k=0;while(p.any()){++k;B q=p;while(q.any()){int v=q._Find_first();p.reset(v);q.reset(v);q&=~c.edges[v];}}return k;}
// Exhaustive include/exclude at a maximum-degree vertex; color bound is optional pruning.
bool search(Case&c,B p,int needed){++c.calls;if(!needed)return true;if(p.count()<(size_t)needed||color_bound(c,p)<needed)return false;int v=-1,deg=-1;for(int i=p._Find_first();i<(int)c.values.size();i=p._Find_next(i)){int d=(p&c.edges[i]).count();if(d>deg){deg=d;v=i;}}assert(v>=0);p.reset(v);B nxt=p&c.edges[v];for(int u:c.picked)nxt&=~c.banned[v][u];c.picked.push_back(v);if(search(c,nxt,needed-1))return true;c.picked.pop_back();return search(c,p,needed);}
int main(){// Independent inventory of projected short rows: the weighted 3-coordinate interval is contiguous.
set<int> avalues;for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)for(int z=-3;z<=3;z++)avalues.insert(x+3*y+5*z);assert(avalues.size()==55&&*avalues.begin()==-27&&*avalues.rbegin()==27);
set<Q> rows;for(int a=-27;a<=27;a++)for(int b=-3;b<=3;b++)for(int c=-3;c<=3;c++)for(int d=-3;d<=3;d++){Q q=qnorm({a,b,c,d});if(q!=Q{}&&accumulate(q.begin(),q.end(),0)%2==0)rows.insert(q);}
vector<pair<S,unsigned>> tern;vector<unsigned> four;for(unsigned m=0;m<64;m++)if(__builtin_popcount(m)==4)four.push_back(m);for(int n=0;n<729;n++){int t=n;S s{};unsigned supp=0;for(int i=0;i<6;i++){s[i]=t%3-1;t/=3;if(s[i])supp|=1u<<i;}tern.push_back({s,supp});}
int id=-1,degenerate=0,excluded=0;for(Q q:rows){id++;Case c;set<V> labels;Map span,odd,even;bool fail=false;for(auto [s,supp]:tern){V x=quotient(q,collapse(s));if(supp&&x==V{}){fail=true;break;}span[x]|=63^supp;if(__builtin_popcount(supp)%2)labels.insert(proj(x));unsigned mask=0;for(int i=0;i<15;i++)if((supp&four[i])==supp)mask|=1u<<i;if(__builtin_popcount(supp)%2)odd[x]|=mask;else even[x]|=mask;}if(fail){degenerate++;continue;}
for(int i=0;i<6;i++){S s{};s[i]=1;assert(labels.erase(proj(quotient(q,collapse(s))))==1);}c.values.assign(labels.begin(),labels.end());int n=c.values.size();c.edges.resize(n);c.banned.assign(n,vector<B>(n));
// Exact quotient directions of all short rows; use tuple arithmetic throughout.
set<V> shortdirs;for(int a=-27;a<=27;a++)for(int b=-3;b<=3;b++)for(int d=-3;d<=3;d++)for(int e=-3;e<=3;e++){V v=quotient(q,{a,b,d,e});if(v!=V{})shortdirs.insert(primitive(v));}
vector<unsigned> single(n);vector<vector<unsigned>> pairmask(n,vector<unsigned>(n));for(int i=0;i<n;i++){V x=c.values[i];single[i]=get(odd,x);for(int j=0;j<i;j++){V y=c.values[j],p=add(x,y),m=add(x,y,-1);if((get(span,x)|get(span,y)|get(span,p)|get(span,m))==63){c.edges[i].set(j);c.edges[j].set(i);}pairmask[i][j]=pairmask[j][i]=get(even,p)|get(even,m);}}
Map cache;auto badsum=[&](V x){x=proj(x);auto it=cache.find(x);if(it!=cache.end())return it->second;unsigned bad=0;for(auto [y,m]:odd){V d=add(x,y,-1);if(d==V{}||!shortdirs.count(primitive(d)))bad|=m;if(bad==FULL)break;}cache[x]=bad;return bad;};
long long triples=0,banned=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(c.edges[i][j])for(int k=0;k<j;k++)if(c.edges[i][k]&&c.edges[j][k]){triples++;unsigned m=single[i]|single[j]|single[k]|pairmask[i][j]|pairmask[j][k]|pairmask[i][k];for(int s:{-1,1})for(int t:{-1,1})if(m!=FULL)m|=badsum(add(add(c.values[i],c.values[j],s),c.values[k],t));if(m!=FULL){banned++;c.banned[i][j].set(k);c.banned[j][i].set(k);c.banned[i][k].set(j);c.banned[k][i].set(j);c.banned[j][k].set(i);c.banned[k][j].set(i);}}
B p;for(int i=0;i<n;i++)p.set(i);bool hit=search(c,p,32);assert(!hit);excluded++;cout<<id<<' ';for(int x:q)cout<<x<<' ';cout<<"v="<<n<<" triples="<<triples<<" forbidden="<<banned<<" nodes="<<c.calls<<" hit="<<hit<<'\n';}
cout<<"rows="<<rows.size()<<" degenerate="<<degenerate<<" excluded="<<excluded<<'\n';assert(rows.size()==209&&degenerate==15&&excluded==194);}
