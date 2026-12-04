#include <bits/stdc++.h>
using namespace std;
#include "inventory.hpp"
using S=array<int,6>;using B=bitset<182>;
V plusv(V a,V b,int s=1){for(int i=0;i<3;i++)a[i]+=s*b[i];return a;}
V canon(V v){V w{};for(int i=0;i<3;i++)w[i]=-v[i];return min(v,w);}
V project(P p,S x){return img(p,x[0]+3*x[1],{x[2],x[3],x[4],x[5]});}
vector<pair<S,unsigned>> tern;vector<B> G;long long calls;
int maxcol(B p){int n=0;while(p.any()){++n;B r=p;while(r.any()){int v=r._Find_first();p.reset(v);r.reset(v);r&=~G[v];}}return n;}
bool search(B p,int k){++calls;if(!k)return true;if(p.count()<(size_t)k)return false;vector<int> order,col;int c=0;B rem=p;while(rem.any()){++c;B avail=rem;while(avail.any()){int v=avail._Find_first();order.push_back(v);col.push_back(c);rem.reset(v);avail.reset(v);avail&=~G[v];}}for(int i=(int)order.size()-1;i>=0;i--){if(col[i]<k)return false;int v=order[i];p.reset(v);if(search(p&G[v],k-1))return true;}return false;}
int main(){auto pp=inventory();cerr<<"inventory "<<pp.size()<<'\n';for(int n=0;n<729;n++){int t=n;S s;unsigned supp=0;for(int i=0;i<6;i++){s[i]=t%3-1;t/=3;if(s[i])supp|=1<<i;}tern.push_back({s,supp});}for(P p:pp){for(int x:p)cout<<x<<' ';map<V,unsigned> span;set<V> labels;bool deg=false;for(auto [s,supp]:tern){V v=project(p,s);if(supp&&v==V{}){deg=true;break;}span[v]|=63^supp;if(__builtin_popcount(supp)%2)labels.insert(canon(v));}if(deg){cout<<"degenerate\n";continue;}
bool old=false;for(int i=2;i<6;i++)for(int j=i+1;j<6;j++)for(int a=-3;a<=3;a++)for(int b=-3;b<=3;b++)if(a&&b){S s{};s[i]=a;s[j]=b;if(project(p,s)==V{})old=true;}
for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)for(int k=j+1;k<6;k++){V first{};for(int a=-3;a<=3;a++)for(int b=-3;b<=3;b++)for(int c=-3;c<=3;c++){if(!a&&!b&&!c)continue;S s{};s[i]=a;s[j]=b;s[k]=c;if(project(p,s)!=V{})continue;V v=norm(V{a,b,c});if(first==V{})first=v;else if(first!=v)old=true;}}if(old){cout<<"covered\n";continue;}
for(int i=0;i<6;i++){S s{};s[i]=1;assert(labels.erase(canon(project(p,s)))==1);}vector<V> val(labels.begin(),labels.end());int n=val.size();G.assign(n,B());long long edges=0;auto get=[&](V v){auto i=span.find(v);return i==span.end()?0:i->second;};for(int i=0;i<n;i++)for(int j=0;j<i;j++){V x=val[i],y=val[j];if((get(x)|get(y)|get(plusv(x,y))|get(plusv(x,y,-1)))==63){G[i].set(j);G[j].set(i);edges++;}}B all;for(int i=0;i<n;i++)all.set(i);calls=0;bool hit=search(all,32);cout<<"v="<<n<<" edges="<<edges<<" hit="<<hit<<'\n';}}
