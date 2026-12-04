#include <algorithm>
#include <chrono>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <set>
#include <unordered_set>
#include <vector>
using namespace std;using U=__uint128_t;int pc(U x){return __builtin_popcountll(uint64_t(x))+__builtin_popcountll(uint64_t(x>>64));}int ctz(U x){return uint64_t(x)?__builtin_ctzll(uint64_t(x)):64+__builtin_ctzll(uint64_t(x>>64));}U one(int x){return U(1)<<x;}U low(int n){return n?(one(n)-1):0;}
struct Shape{U o=0,i=0;int w=0;vector<pair<int,int>>es;};struct Row{U o,i;int t,p;};struct Target{U o=0,i=0;int q=0,w=0,f=0;vector<pair<int,int>> per;};
vector<Shape>ts;vector<Row>rows;vector<int>by[2][128],path;int limit,sp,H,C,nodes,deg=0,bad=0,accepted=0;bool stop;Target*tg;chrono::steady_clock::time_point until;mt19937 rng;
struct DSU{int p[128],sz[128];vector<pair<int,int>>hist;void reset(){iota(p,p+128,0);fill(sz,sz+128,1);hist.clear();}int root(int x){while(p[x]!=x)x=p[x];return x;}bool link(int a,int b){a=root(a);b=root(b);if(a==b)return false;if(sz[a]<sz[b])swap(a,b);p[b]=a;sz[a]+=sz[b];hist.emplace_back(a,b);return true;}void undo(int h){while((int)hist.size()>h){auto[a,b]=hist.back();hist.pop_back();p[b]=b;sz[a]-=sz[b];}}} dsu;
bool capture(int sink){deg++;vector<pair<int,int>>pre;for(int j:path)for(auto[a,b]:ts[rows[j].t].es)pre.emplace_back(rows[j].p+a,rows[j].p+b);int q=tg->q,D=0;for(auto[a,b]:tg->per)D=max(D,abs(a-b));int roof=C+(q+6)*D+q+128;vector<int>nx(roof+1,-1),in(roof+1),ou(roof+1),seen(roof+1);auto ins=[&](int a,int b){if(a<=roof)nx[a]=b,ou[a]++;if(b<=roof)in[b]++;};for(auto[a,b]:pre)ins(a,b);for(int j=0;C+j*q<=roof;j++)for(auto[a,b]:tg->per)ins(C+j*q+a,C+j*q+b);for(int i=0;i<=roof;i++)if(in[i]!=1||ou[i]!=(i!=sink))return false;
 for(int i=0;i<=roof;i++){if(seen[i])continue;int u=i;while(u>=0&&u<=roof&&!seen[u]){seen[u]=i+1;u=nx[u];}if(u>=0&&u<=roof&&seen[u]==i+1){bad++;return false;}}
 cout<<"CAP "<<C<<" "<<q<<" "<<sink<<" "<<pre.size()<<" "<<tg->per.size()<<"\n";for(auto[a,b]:pre)cout<<a<<" "<<b<<"\n";for(auto[a,b]:tg->per)cout<<a<<" "<<b<<"\n";cout<<flush;accepted++;return true;
}
bool dfs(U O,U I,int sink){if(++nodes>limit){stop=true;return false;}if(!(nodes&1023)&&chrono::steady_clock::now()>until){stop=true;return false;}if(!I)return !O?sink>=0&&capture(sink):sink<0&&pc(O)==1&&ctz(O)%2==sp&&capture(ctz(O));int best=100000,bv=0,bk=0;
 for(int k:{0,1}){U bits=k?I:O;while(bits){int v=ctz(bits);bits&=bits-1;int n=(sink<0&&k==0&&v%2==sp);
  for(int r:by[k][v]){auto&x=rows[r];if(!(x.o&~O)&&!(x.i&~I)&&++n>=best)break;}
  if(n<best){best=n;bv=v;bk=k;if(!n)return false;}
 }}
 if(sink<0 && bk==0 && bv%2==sp && dfs(O^one(bv),I,bv))return true;
 for(int r:by[bk][bv]){auto&x=rows[r];if(stop)break;if((x.o&~O)||(x.i&~I))continue;int h=dsu.hist.size();bool ok=true;for(auto[a,b]:ts[x.t].es)if(!dsu.link(x.p+a,x.p+b)){ok=false;break;}
  if(ok){path.push_back(r);if(dfs(O^x.o,I^x.i,sink))return true;path.pop_back();}dsu.undo(h);
 }return false;
}
int main(int argc,char**argv){int seed,tm,quota,nt,nLs,allflux;cin>>seed>>tm>>limit>>quota>>nt>>nLs>>allflux;rng.seed(seed);vector<int>ls(nLs);for(int&L:ls)cin>>L;for(int k=0;k<nt;k++){int n;cin>>n;Shape t;while(n--){int a,b;cin>>a>>b;t.o|=one(a);t.i|=one(b);t.w=max({t.w,a,b});t.es.emplace_back(a,b);}ts.push_back(t);}
 vector<Target> targets;unordered_set<uint64_t>un;for(int in=1;in<argc;in++){ifstream fs(argv[in]);uint64_t lo,hi;int n;while(fs>>lo>>hi>>n){Target t;U m=U(lo)|(U(hi)<<64);int pos=0;for(int j=0;j<n;j++){int k,d;fs>>k>>d;while(k--){int a,b;fs>>a>>b;t.per.emplace_back(pos+a,pos+b);}pos+=d;}t.q=pos;for(int z=0;z<64;z++){if(m&(U(1)<<(2*z)))t.o|=one(z);if(m&(U(2)<<(2*z)))t.i|=one(z);if(m>>(2*z))t.w=z;}
  U ev=~U(0)/3;t.f=pc(t.o&ev)-pc(t.i&ev);if(t.f%4!=0 && (t.f-1)%4!=0)continue;if(!allflux && t.f!=0&&t.f!=1)continue;
  uint64_t h=lo^(hi*0x9e3779b97f4a7c15ULL);for(auto[a,b]:t.per)h=(h^(a*989+b))*1099511628211ULL;if(!un.insert(h).second)continue;targets.push_back(t);}}
 vector<pair<int,int>>jobs;for(int i=0;i<(int)targets.size();i++)for(int L:ls)if(L+targets[i].w<127)jobs.emplace_back(i,L);shuffle(jobs.begin(),jobs.end(),rng);int done=0,aborts=0,skip=0;long long total=0;until=chrono::steady_clock::now()+chrono::seconds(tm);
 for(auto [z,L]:jobs){if(chrono::steady_clock::now()>until||accepted>=quota)break;tg=&targets[z];C=L;H=L+tg->w;U O=low(L)|(tg->o<<L),I=low(L)|(tg->i<<L),ev=~U(0)/3;int f=pc(O&ev)-pc(I&ev);if(f%4 && (f-1)%4){skip++;continue;}sp= (f-1)%4==0?0:1;rows.clear();for(auto& part:by)for(auto&v:part)v.clear();
  for(int i=0;i<(int)ts.size();i++){auto&t=ts[i];for(int p=0;p+t.w<=H;p++){U o=t.o<<p,i2=t.i<<p;if((o&~O)||(i2&~I))continue;int j=rows.size();rows.push_back({o,i2,i,p});for(auto[a,b]:t.es){by[0][p+a].push_back(j);by[1][p+b].push_back(j);}}}
  dsu.reset();path.clear();nodes=0;stop=false;dfs(O,I,-1);if(stop)aborts++;total+=nodes;done++;
 }
 cout<<"END targets="<<targets.size()<<" jobs="<<jobs.size()<<" tried="<<done<<" skipped="<<skip<<" capped="<<aborts<<" nodes="<<total<<" degree="<<deg<<" cyclic="<<bad<<" accepted="<<accepted<<"\n";
}
