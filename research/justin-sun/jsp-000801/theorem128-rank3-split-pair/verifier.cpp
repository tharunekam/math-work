#include <bits/stdc++.h>
using namespace std;
#define INDEPENDENT
#include "inventory.hpp"
using B=bitset<182>;
V plusv(V a,V b,int s=1){for(int i=0;i<3;i++)a[i]+=s*b[i];return a;}
V antip(V v){for(int x:v){if(x>0)return v;if(x<0){for(int& y:v)y=-y;return v;}}return v;}
vector<pair<V,int>> sums(const vector<V>& b,int mask){vector<pair<V,int>> v{{V{},0}};for(int i=0;i<6;i++)if(mask>>i&1){auto old=v;v.clear();for(auto [x,k]:old)for(int c=-1;c<=1;c++)v.push_back({plusv(x,b[i],c),k+(c!=0)});}return v;}
vector<B> E;int bound(B p){int n=0;while(p.any()){++n;B r=p;while(r.any()){int v=r._Find_first();p.reset(v);r.reset(v);r&=~E[v];}}return n;}
bool solve(B p,int k){if(!k)return true;if(p.count()<(size_t)k||bound(p)<k)return false;int best=-1,deg=-1;for(int v=p._Find_first();v<182;v=p._Find_next(v)){int d=(E[v]&p).count();if(d>deg){best=v;deg=d;}}p.reset(best);return solve(p&E[best],k-1)||solve(p,k);}
int main(){auto pp=inventory();cerr<<"inventory "<<pp.size()<<'\n';for(P p:pp){for(int x:p)cout<<x<<' ';vector<V> b{{1,0,0},{3,0,0}};for(int i=0;i<4;i++){Q q{};q[i]=1;b.push_back(img(p,0,q));}auto all=sums(b,63);bool deg=false;for(auto [v,s]:all)if(v==V{}&&s)deg=true;if(deg){cout<<"degenerate\n";continue;}
bool old=false;for(int i=2;i<6;i++)for(int j=i+1;j<6;j++)for(int a=-3;a<=3;a++)for(int c=-3;c<=3;c++)if(a&&c&&plusv(plusv(V{},b[i],a),b[j],c)==V{})old=true;
for(int mask=0;mask<64;mask++)if(__builtin_popcount(mask)==3){vector<V> c;for(int i=0;i<6;i++)if(mask>>i&1)c.push_back(b[i]);set<V> ker;for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)for(int z=-3;z<=3;z++)if((x||y||z)&&plusv(plusv(plusv(V{},c[0],x),c[1],y),c[2],z)==V{})ker.insert(norm(V{x,y,z}));if(ker.size()>1)old=true;}if(old){cout<<"covered\n";continue;}
set<V> lab;for(auto [v,s]:all)if(s%2)lab.insert(antip(v));for(V v:b)assert(lab.erase(antip(v))==1);vector<V> a(lab.begin(),lab.end());int n=a.size();E.assign(n,B());array<set<V>,6> five;for(int i=0;i<6;i++)for(auto [v,s]:sums(b,63^(1<<i)))five[i].insert(v);long long edges=0;for(int i=0;i<n;i++)for(int j=0;j<i;j++){V p=plusv(a[i],a[j]),m=plusv(a[i],a[j],-1);bool ok=true;for(int k=0;k<6;k++)if(!five[k].count(a[i])&&!five[k].count(a[j])&&!five[k].count(p)&&!five[k].count(m))ok=false;if(ok){E[i].set(j);E[j].set(i);edges++;}}B allp;for(int i=0;i<n;i++)allp.set(i);bool hit=solve(allp,32);cout<<"v="<<n<<" edges="<<edges<<" hit="<<hit<<'\n';}}
