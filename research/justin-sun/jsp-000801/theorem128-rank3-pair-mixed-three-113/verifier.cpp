#include <bits/stdc++.h>
#ifndef P
#error define P
#endif
#ifndef K
#error define K
#endif
using namespace std;using Q=array<int,4>;using V=array<int,3>;using B=bitset<182>;
V plusv(V a,V b,int sign=1){for(int j=0;j<3;j++)a[j]+=sign*b[j];return a;}
V antip(V v){for(int x:v){if(x>0)return v;if(x<0){for(int& y:v)y=-y;return v;}}return v;}
V direction(V v){int d=0;for(int x:v)d=gcd(d,abs(x));if(d)for(int& x:v)x/=d;return antip(v);}
V image(Q x,Q q){int p=3;while(!q[p])--p;V v{};int k=0;for(int j=0;j<4;j++)if(j!=p)v[k++]=q[p]*x[j]-x[p]*q[j];return v;}
struct Hash{size_t operator()(V v)const{size_t h=0;for(int x:v)h=h*1000033+hash<int>{}(x);return h;}};using Set=unordered_set<V,Hash>;using Map=unordered_map<V,unsigned,Hash>;
vector<pair<V,int>> sums(const vector<V>& b,int mask,int bound){vector<pair<V,int>> v{{V{},0}};for(int i=0;i<6;i++)if(mask>>i&1){auto old=v;v.clear();for(auto [x,k]:old)for(int c=-bound;c<=bound;c++)v.push_back({plusv(x,b[i],c),k+(c!=0)});}return v;}
vector<B> E;vector<vector<B>> H;vector<int> chosen;long long nodes;
int bound(B p){int n=0;while(p.any()){++n;B r=p;while(r.any()){int v=r._Find_first();p.reset(v);r.reset(v);r&=~E[v];}}return n;}
bool solve(B p,int k){++nodes;if(!k)return true;if(p.count()<(size_t)k||bound(p)<k)return false;int best=-1,deg=-1;for(int v=p._Find_first();v<182;v=p._Find_next(v)){int d=(E[v]&p).count();if(d>deg){best=v;deg=d;}}p.reset(best);B next=p&E[best];for(int u:chosen)next&=~H[u][best];chosen.push_back(best);if(solve(next,k-1))return true;chosen.pop_back();return solve(p,k);}
int main(int argc,char**argv){set<Q> rows,box;for(int z=0;z<117649;z++){int n=z;array<int,6>x;for(int&i:x){i=n%7-3;n/=7;}Q q{P*(x[0]+3*x[1])-K*x[2],P*(x[3]-x[2]),P*(x[4]-3*x[2]),P*x[5]};box.insert(q);if(q==Q{})continue;int g=0;for(int i:q)g=gcd(g,abs(i));for(int i:q)if(i){if(i<0)g=-g;break;}for(int&i:q)i/=g;if(accumulate(q.begin(),q.end(),0)%2)continue;q[3]=abs(q[3]);rows.insert(q);}int index=0;for(Q q:rows){int id=index++;if(argc==3&&id%stoi(argv[1])!=stoi(argv[2]))continue;for(int x:q)cout<<x<<' ';vector<V> b;for(Q x:vector<Q>{{P,0,0,0},{3*P,0,0,0},{-K,-P,-3*P,0},{0,P,0,0},{0,0,P,0},{0,0,0,P}})b.push_back(image(x,q));auto all=sums(b,63,1);bool deg=false;for(auto [v,s]:all)if(v==V{}&&s)deg=true;if(deg){cout<<"degenerate\n";continue;}
bool complement=false;for(auto [v,s]:sums(b,60,3))if(v==V{}&&s)complement=true;if(complement){cout<<"complement\n";continue;}
// A pair of independent short relations on a triple is equivalent to two distinct primitive coefficient directions.
bool old=false;for(int mask=0;mask<64;mask++)if(__builtin_popcount(mask)==3){vector<V> c;for(int i=0;i<6;i++)if(mask>>i&1)c.push_back(b[i]);set<V> ker;for(int x=-3;x<=3;x++)for(int y=-3;y<=3;y++)for(int z=-3;z<=3;z++)if((x||y||z)&&plusv(plusv(plusv(V{},c[0],x),c[1],y),c[2],z)==V{})ker.insert(direction({x,y,z}));if(ker.size()>1)old=true;}for(int i=0;i<6;i++)for(int j=i+1;j<6;j++)if(i!=0||j!=1)for(int a:{-3,-1,1,3})for(int c:{-3,-1,1,3})if(abs(a*c)==3&&plusv(plusv(V{},b[i],a),b[j],c)==V{})old=true;if(old){cout<<"covered\n";continue;}
int earlier=0;for(int k=1;k<=11;k+=2)for(int i=2;i<6;i++)for(int j=2;j<6;j++)if(i!=j)for(int x:{-1,1})for(int y:{-2,2})if(plusv(plusv(plusv(V{},b[0],k),b[i],x),b[j],y)==V{}&&!earlier)earlier=k;if(earlier){cout<<"covered"<<earlier<<'\n';continue;}
int earlier13=0;for(int k=2;k<=12;k+=2)for(int i=2;i<6;i++)for(int j=2;j<6;j++)if(i!=j)for(int x:{-1,1})for(int y:{-3,3})if(plusv(plusv(plusv(V{},b[0],k),b[i],x),b[j],y)==V{}&&!earlier13)earlier13=k;if(earlier13){cout<<"covered13-"<<earlier13<<'\n';continue;}
int earlier23=0;for(int k=1;k<=11;k+=2)for(int i=2;i<6;i++)for(int j=2;j<6;j++)if(i!=j)for(int x:{-2,2})for(int y:{-3,3})if(plusv(plusv(plusv(V{},b[0],k),b[i],x),b[j],y)==V{}&&!earlier23)earlier23=k;if(earlier23){cout<<"covered23-"<<earlier23<<'\n';continue;}
bool equal=false;for(int k=2;k<=12;k+=2)for(int r=1;r<=3;r++)for(int i=2;i<6;i++)for(int j=i+1;j<6;j++)for(int a:{-r,r})for(int c:{-r,r})if(plusv(plusv(plusv(V{},b[0],k),b[i],a),b[j],c)==V{})equal=true;if(equal){cout<<"coveredEqual\n";continue;}
// Independently detect the previously certified three-unit family.
bool prior111=false;for(int k=1;k<=11;k+=2)for(int i=2;i<6;i++)for(int j=i+1;j<6;j++)for(int l=j+1;l<6;l++)for(int u:{-1,1})for(int v:{-1,1})for(int w:{-1,1})if(plusv(plusv(plusv(plusv(V{},b[0],k),b[i],u),b[j],v),b[l],w)==V{})prior111=true;if(prior111){cout<<"covered111\n";continue;}
// PR209: independent signed evaluation of all placements of 1,1,2.
bool prior112=false;for(int k=2;k<=12;k+=2)for(int i=2;i<6;i++)for(int j=i+1;j<6;j++)for(int l=2;l<6;l++)if(l!=i&&l!=j)for(int u:{-1,1})for(int v:{-1,1})for(int w:{-2,2})if(plusv(plusv(plusv(plusv(V{},b[0],k),b[i],u),b[j],v),b[l],w)==V{})prior112=true;if(prior112){cout<<"covered112\n";continue;}
set<V> lab;for(auto [v,s]:all)if(s%2)lab.insert(antip(v));for(V v:b)assert(lab.erase(antip(v))==1);vector<V> a(lab.begin(),lab.end());int n=a.size();E.assign(n,B());H.assign(n,vector<B>(n));array<Set,6> five;for(int i=0;i<6;i++)for(auto [v,s]:sums(b,63^(1<<i),1))five[i].insert(v);array<Set,15> odd,even;int l=0;for(int m=0;m<64;m++)if(__builtin_popcount(m)==4){for(auto [v,s]:sums(b,m,1))(s%2?odd[l]:even[l]).insert(v);l++;}
Set dirs;for(Q x:box){V v=image(x,q);if(v!=V{})dirs.insert(direction(v));}
Map cache[3];auto masks=[&](V v,int type){v=antip(v);auto it=cache[type].find(v);if(it!=cache[type].end())return it->second;unsigned m=0;for(int i=0;i<15;i++){bool yes=false;if(type==0)yes=odd[i].count(v);else if(type==1)yes=even[i].count(v);else for(V y:odd[i]){V d=plusv(v,y,-1);if(d==V{}||!dirs.count(direction(d))){yes=true;break;}}if(yes)m|=1<<i;}cache[type][v]=m;return m;};
long long edges=0,tris=0,forbid=0;vector<unsigned> sm(n);vector<vector<unsigned>> pm(n,vector<unsigned>(n));for(int i=0;i<n;i++){sm[i]=masks(a[i],0);for(int j=0;j<i;j++){V p=plusv(a[i],a[j]),m=plusv(a[i],a[j],-1);bool ok=true;for(int k=0;k<6;k++)if(!five[k].count(a[i])&&!five[k].count(a[j])&&!five[k].count(p)&&!five[k].count(m))ok=false;if(ok){E[i].set(j);E[j].set(i);edges++;}pm[i][j]=pm[j][i]=masks(p,1)|masks(m,1);}}
{B p;for(int i=0;i<n;i++)p.set(i);nodes=0;chosen.clear();if(!solve(p,32)){cout<<"v="<<n<<" edges="<<edges<<" graph=excluded\n";continue;}chosen.clear();}const unsigned FULL=32767;for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(E[i][j])for(int k=0;k<j;k++)if(E[i][k]&&E[j][k]){++tris;unsigned m=sm[i]|sm[j]|sm[k]|pm[i][j]|pm[i][k]|pm[j][k];for(int s:{-1,1})for(int t:{-1,1})if(m!=FULL)m|=masks(plusv(plusv(a[i],a[j],s),a[k],t),2);if(m!=FULL){++forbid;H[i][j].set(k);H[j][i].set(k);H[i][k].set(j);H[k][i].set(j);H[j][k].set(i);H[k][j].set(i);}}
B p;for(int i=0;i<n;i++)p.set(i);nodes=0;chosen.clear();bool hit=solve(p,32);cout<<"v="<<n<<" edges="<<edges<<" triples="<<tris<<" forbidden="<<forbid<<" nodes="<<nodes<<" hit="<<hit<<'\n';}
}
