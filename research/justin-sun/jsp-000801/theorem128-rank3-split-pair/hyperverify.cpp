#include <bits/stdc++.h>
using namespace std; 
#define INDEPENDENT
#include "inventory.hpp"
using B=bitset<182>;
V plusv(V a,V b,int sign=1){for(int j=0;j<3;j++)a[j]+=sign*b[j];return a;}
V antip(V v){for(int x:v){if(x>0)return v;if(x<0){for(int& y:v)y=-y;return v;}}return v;}
V direction(V v){int d=0;for(int x:v)d=gcd(d,abs(x));if(d)for(int& x:v)x/=d;return antip(v);}
struct Hash{size_t operator()(V v)const{size_t h=0;for(int x:v)h=h*1000033+hash<int>{}(x);return h;}};using Set=unordered_set<V,Hash>;using Map=unordered_map<V,unsigned,Hash>;
vector<pair<V,int>> sums(const vector<V>& b,int mask,int bound){vector<pair<V,int>> v{{V{},0}};for(int i=0;i<6;i++)if(mask>>i&1){auto old=v;v.clear();for(auto [x,k]:old)for(int c=-bound;c<=bound;c++)v.push_back({plusv(x,b[i],c),k+(c!=0)});}return v;}
vector<B> E;vector<vector<B>> H;vector<int> chosen;long long nodes;
int bound(B p){int n=0;while(p.any()){++n;B r=p;while(r.any()){int v=r._Find_first();p.reset(v);r.reset(v);r&=~E[v];}}return n;}
bool solve(B p,int k){++nodes;if(!k)return true;if(p.count()<(size_t)k||bound(p)<k)return false;int best=-1,deg=-1;for(int v=p._Find_first();v<182;v=p._Find_next(v)){int d=(E[v]&p).count();if(d>deg){best=v;deg=d;}}p.reset(best);B next=p&E[best];for(int u:chosen)next&=~H[u][best];chosen.push_back(best);if(solve(next,k-1))return true;chosen.pop_back();return solve(p,k);}
int main(int argc,char**argv){vector<P> qs{{0,1,-6,-1,6,-3},{0,1,-4,-1,4,-2},{0,2,-5,-2,5,-1},{0,3,-4,-3,4,-5},{0,3,-4,-3,4,-2},{0,4,-5,-4,5,-3},{0,5,-6,-5,6,-3},{1,-6,-4,-3,-1,-6},{1,-6,-2,-3,-2,6},{1,-5,-3,-3,-2,1},{1,-5,-3,-2,-2,4},{1,-4,-4,-3,-2,-4},{1,-3,-3,-2,-1,-3},{2,-6,-3,-6,-2,-3},{2,-5,-4,-4,-4,2},{2,-4,-4,-4,-3,-2},{3,-6,-6,-5,-3,-4}};int index=0;for(P q:qs){int id=index++;if(argc==3&&id%stoi(argv[1])!=stoi(argv[2]))continue;for(int x:q)cout<<x<<' ';vector<V> b{{1,0,0},{3,0,0}};for(int i=0;i<4;i++){Q x{};x[i]=1;b.push_back(img(q,0,x));}auto all=sums(b,63,1);bool deg=false;for(auto [v,s]:all)if(v==V{}&&s)deg=true;if(deg){cout<<"degenerate\n";continue;}
// A pair of independent short relations on a triple is equivalent to two distinct primitive coefficient directions.
bool old=false;for(int mask=0;mask<64;mask++)if(__builtin_popcount(mask)==3){vector<V> c;for(int i=0;i<6;i++)if(mask>>i&1)c.push_back(b[i]);set<V> ker;for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)for(int z=-3;z<=3;z++)if((x||y||z)&&plusv(plusv(plusv(V{},c[0],x),c[1],y),c[2],z)==V{})ker.insert(direction({x,y,z}));if(ker.size()>1)old=true;}if(old){cout<<"covered\n";continue;}
set<V> lab;for(auto [v,s]:all)if(s%2)lab.insert(antip(v));for(V v:b)assert(lab.erase(antip(v))==1);vector<V> a(lab.begin(),lab.end());int n=a.size();E.assign(n,B());H.assign(n,vector<B>(n));array<Set,6> five;for(int i=0;i<6;i++)for(auto [v,s]:sums(b,63^(1<<i),1))five[i].insert(v);array<Set,15> odd,even;int l=0;for(int m=0;m<64;m++)if(__builtin_popcount(m)==4){for(auto [v,s]:sums(b,m,1))(s%2?odd[l]:even[l]).insert(v);l++;}
Set dirs;for(int x=-12;x<=12;x++)for(int y=-3;y<=3;y++)for(int z=-3;z<=3;z++)for(int w=-3;w<=3;w++)for(int t=-3;t<=3;t++){V v=img(q,x,{y,z,w,t});if(v!=V{})dirs.insert(direction(v));}
Map cache[3];auto masks=[&](V v,int type){v=antip(v);auto it=cache[type].find(v);if(it!=cache[type].end())return it->second;unsigned m=0;for(int i=0;i<15;i++){bool yes=false;if(type==0)yes=odd[i].count(v);else if(type==1)yes=even[i].count(v);else for(V y:odd[i]){V d=plusv(v,y,-1);if(d==V{}||!dirs.count(direction(d))){yes=true;break;}}if(yes)m|=1<<i;}cache[type][v]=m;return m;};
long long edges=0,tris=0,forbid=0;vector<unsigned> sm(n);vector<vector<unsigned>> pm(n,vector<unsigned>(n));for(int i=0;i<n;i++){sm[i]=masks(a[i],0);for(int j=0;j<i;j++){V p=plusv(a[i],a[j]),m=plusv(a[i],a[j],-1);bool ok=true;for(int k=0;k<6;k++)if(!five[k].count(a[i])&&!five[k].count(a[j])&&!five[k].count(p)&&!five[k].count(m))ok=false;if(ok){E[i].set(j);E[j].set(i);edges++;}pm[i][j]=pm[j][i]=masks(p,1)|masks(m,1);}}
const unsigned FULL=32767;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(E[i][j])for(int k=0;k<j;k++)if(E[i][k]&&E[j][k]){++tris;unsigned m=sm[i]|sm[j]|sm[k]|pm[i][j]|pm[i][k]|pm[j][k];for(int s:{-1,1})for(int t:{-1,1})if(m!=FULL)m|=masks(plusv(plusv(a[i],a[j],s),a[k],t),2);if(m!=FULL){++forbid;H[i][j].set(k);H[j][i].set(k);H[i][k].set(j);H[k][i].set(j);H[j][k].set(i);H[k][j].set(i);}}
B p;for(int i=0;i<n;i++)p.set(i);nodes=0;chosen.clear();bool hit=solve(p,32);cout<<"v="<<n<<" edges="<<edges<<" triples="<<tris<<" forbidden="<<forbid<<" nodes="<<nodes<<" hit="<<hit<<'\n';}
}
