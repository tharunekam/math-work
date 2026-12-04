#include <algorithm>
#include <array>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <fstream>
#include <immintrin.h>
#include <cstdlib>
#include <numeric>
#include <queue>
#include <random>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;using U=__uint128_t;
struct Hash{size_t operator()(U x)const{uint64_t a=x,b=x>>64;a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;b=(b^(b>>27))*0x94d049bb133111ebULL;return a^(b*0x9e3779b97f4a7c15ULL);}};
struct T{U mask;vector<pair<int,int>> es;};struct E{int to,t,delta;};struct N{U m;int p,prev,t;bool used;vector<E> out;int extra=0;};
vector<T>tiles;vector<N> graph;int mobile=0,initialSink=0;vector<pair<int,int>>fixedPre;int candidates=0,validwind=0,cycleissues=0,emitted=0,largest=0,sink=0,dummy;unordered_set<uint64_t> periodkeys;
int span(U x){uint64_t hi=x>>64;return hi?64-__builtin_clzll(hi)/2:x?32-__builtin_clzll((uint64_t)x)/2:0;}
int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
struct Components{
 vector<int> a,sz;vector<pair<int,int>> hist;
 Components(int n=0):a(n),sz(n,1){for(int i=0;i<n;i++)a[i]=i;}
 int root(int x){while(a[x]!=x)x=a[x];return x;}
 bool link(int x,int y){x=root(x);y=root(y);if(x==y)return false;if(sz[x]<sz[y])swap(x,y);a[y]=x;sz[x]+=sz[y];hist.emplace_back(x,y);return true;}
 void rewind(size_t h){while(hist.size()>h){auto [x,y]=hist.back();hist.pop_back();a[y]=y;sz[x]-=sz[y];}}
};
void dumpstate(int id){static const char*path=getenv("UPPER_STATE_SAMPLE");static int wrote=0;if(!path||wrote>=14000)return;const N&n=graph[id];if(!n.used||n.p<2||n.p>220)return;
 vector<pair<int,int>>e=fixedPre;int sink=initialSink;for(int k=id;graph[k].prev>=0;){auto&v=graph[k];int p=graph[v.prev].p+v.extra;if(v.t==dummy)sink=p;else for(auto[a,b]:tiles[v.t].es)e.emplace_back(a+p,b+p);k=v.prev;}
 vector<int>nx(n.p+66,-1),mark(nx.size());for(auto[a,b]:e)nx[a]=b;for(int k=0;k<(int)nx.size();k++){if(mark[k])continue;int i=k;while(i>=0&&!mark[i]){mark[i]=k+1;i=nx[i];}if(i>=0&&mark[i]==k+1)return;}
 ofstream out(path,ios::app);out<<uint64_t(n.m)<<" "<<uint64_t(n.m>>64)<<" "<<n.p<<" "<<sink<<" "<<e.size();for(auto[a,b]:e)out<<" "<<a<<" "<<b;out<<"\n";wrote++;
}
uint64_t bitrev(uint64_t x){x=((x>>1)&0x5555555555555555ULL)|((x&0x5555555555555555ULL)<<1);x=((x>>2)&0x3333333333333333ULL)|((x&0x3333333333333333ULL)<<2);x=((x>>4)&0x0f0f0f0f0f0f0f0fULL)|((x&0x0f0f0f0f0f0f0f0fULL)<<4);return __builtin_bswap64(x);}
unsigned long long mirrorDisjoint=0,mirrorUnique=0,mirrorBalanced=0;
void savenear(int id){static const char*path=getenv("UPPER_NEAR_PERIODS");static int best[321],counts[321];if(!path||!graph[id].used)return;auto& n=graph[id];int cur=graph[id].prev;
 for(;cur>=0;cur=graph[cur].prev){auto& v=graph[cur];if(!v.used)break;int q=n.p-v.p;if(q>320)break;if(q<8||q%2)continue;int d=pop(n.m^v.m);if(!best[q])best[q]=128;if(d>best[q]+2||counts[q]>=90)continue;
  vector<vector<int>>rs;vector<pair<int,int>>pre;int sink=0;for(int k=id;k!=cur;k=graph[k].prev){auto&m=graph[k];int off=graph[m.prev].p+m.extra-v.p;vector<int>r;for(auto[a,b]:tiles[m.t].es){r.push_back(off+a);r.push_back(off+b);}rs.push_back(r);}for(int k=cur;graph[k].prev>=0;k=graph[k].prev){auto&m=graph[k];int off=graph[m.prev].p+m.extra;if(m.t==dummy)sink=off;else for(auto[a,b]:tiles[m.t].es)pre.emplace_back(off+a,off+b);}
  best[q]=min(best[q],d);counts[q]++;ofstream f(path,ios::app);f<<q<<" "<<v.p<<" "<<sink<<" "<<d<<" "<<uint64_t(v.m)<<" "<<uint64_t(v.m>>64)<<" "<<pre.size();for(auto[a,b]:pre)f<<" "<<a<<" "<<b;for(auto&r:rs){f<<"|";for(int j=0;j<(int)r.size();j++){if(j)f<<" ";f<<r[j];}}f<<"\n";
 }}
int symdist(U m){int w=span(m);if(!w)return 100;uint64_t lo=m,hi=m>>64,o=_pext_u64(lo,0x5555555555555555ULL)|(_pext_u64(hi,0x5555555555555555ULL)<<32),v=_pext_u64(lo,0xaaaaaaaaaaaaaaaaULL)|(_pext_u64(hi,0xaaaaaaaaaaaaaaaaULL)<<32);uint64_t ro=bitrev(v)>>(64-w),ri=bitrev(o)>>(64-w);int best=128;
 for(int W=w;W<=min(126,2*w+1);W++){U O=U(ro)<<(W-w),I=U(ri)<<(W-w),full=(U(1)<<W)-1;int err=2*(pop(O&o)+pop(I&v))+pop(full&~(O|o)&~(I|v));best=min(best,err);}return best;}
void mirrorjoin(int id){if(mobile)return;auto&n=graph[id];int p=n.p,w=span(n.m);if(!p||!w)return;
 U m=n.m;uint64_t lo=m,hi=m>>64,o=_pext_u64(lo,0x5555555555555555ULL)|(_pext_u64(hi,0x5555555555555555ULL)<<32),v=_pext_u64(lo,0xaaaaaaaaaaaaaaaaULL)|(_pext_u64(hi,0xaaaaaaaaaaaaaaaaULL)<<32);uint64_t ro=bitrev(v)>>(64-w),ri=bitrev(o)>>(64-w);
 static __int128_t lcm=0;if(!lcm){lcm=1;for(int k=1;k<=63;k++)lcm=lcm/std::gcd(int(lcm%k),k)*k;}
 for(int W=w;W<=min(125,2*pop(m));W++){U rightO=U(ro)<<(W-w),rightI=U(ri)<<(W-w);if((o&rightO)||(v&rightI))continue;mirrorDisjoint++;U all=(U(1)<<W)-1,emptyO=all^(o|rightO),emptyI=all^(v|rightI);if(emptyO&emptyI)continue;mirrorUnique++;__int128_t sum=0;vector<pair<int,int>>es;int R=2*p+W-1;for(int j=0;j<W;j++)if(emptyO&(U(1)<<j)){int k=j-(W-1)/2;if(W%2==1){if(!k){sum=1;break;}sum+=lcm/k;}es.emplace_back(p+j,R-p-j);}bool balanced=(W%2==1&&sum==0);if(balanced)mirrorBalanced++;static const char*defpath=getenv("UPPER_MIRROR_DEFECTS");if(!balanced&&!defpath)continue;
  for(int k=id;graph[k].prev>=0;){auto &n=graph[k];int x=graph[n.prev].p+n.extra;for(auto[a,b]:tiles[n.t].es){a+=x;b+=x;es.emplace_back(a,b);es.emplace_back(R-b,R-a);}k=n.prev;}
  if((int)es.size()!=R)continue;vector<int>nx(R+1,-1),in(R+1);bool ok=true;for(auto[a,b]:es){if(nx[a]>=0||in[b]++)ok=false;nx[a]=b;}if(!ok)continue;int u=R,len=0;while(u>=0&&len<=R+1){u=nx[u];len++;}if(len!=R+1||u!=-1)continue;
  if(defpath){static unordered_set<uint64_t> dh;uint64_t h=R;for(auto[a,b]:es)if(a+b==R)h=(h^(a+991*b))*1099511628211ULL;if(dh.insert(h).second){ofstream f(defpath,ios::app);f<<R;for(auto[a,b]:es)f<<" "<<a<<" "<<b;f<<"\n";}}
  if(!balanced)continue;
  cout<<"CAP 0 "<<R<<" 0 0 "<<R<<" 1 -1\n";for(auto[a,b]:es)cout<<a<<" "<<b<<"\n";cout<<flush;emitted++;return;
 }}
bool inspect(int entry,const vector<E>&cc,int maxq,int maxout){
 if(!graph[entry].used)return false;int q=0;for(auto e:cc)q+=e.delta;if(!q||q>maxq)return false;candidates++;
 vector<pair<int,int>> pre=fixedPre,per;vector<int> nx(q,-99999);int p=0;
 for(auto e:cc){for(auto[a,b]:tiles[e.t].es){a+=p;b+=p;if(nx[a%q]!=-99999)return false;nx[a%q]=b-a;per.emplace_back(a,b);}p+=e.delta;}
 if((int)per.size()!=q)return false;
 vector<int>counts(q);vector<char>visited(q);for(int i=0;i<q;i++){if(nx[i]==-99999)return false;counts[(i+nx[i]+q*100)%q]++;}for(int c:counts)if(c!=1)return false;
 vector<int>winds;for(int k=0;k<q;k++)if(!visited[k]){int i=k,w=0;while(!visited[i]){visited[i]=1;w+=nx[i];i=(i+nx[i]+q*100)%q;}if(w==0||w%q)return false;winds.push_back(w/q);}
 if(accumulate(winds.begin(),winds.end(),0)!=-1)return false;validwind++;
 int base=graph[entry].p;sink=initialSink;for(int k=entry;graph[k].prev>=0;){auto&v=graph[k];auto&par=graph[v.prev];if(v.t==dummy)sink=par.p+v.extra;for(auto[a,b]:tiles[v.t].es)pre.emplace_back(a+par.p+v.extra,b+par.p+v.extra);k=v.prev;}
 uint64_t hash=1469598103934665603ULL;for(int i=0;i<q;i++)hash=(hash^(nx[(i+q-base%q)%q]+129))*1099511628211ULL;
 if(periodkeys.count(hash))return false;
 int D=0;for(auto[a,b]:per)D=max(D,abs(b-a));int H=base+(q+4)*D+2*q+64;
 vector<int>full(H+1,-1),ins(H+1,0),outs(H+1,0);auto put=[&](int a,int b){if(a<=H){outs[a]++;full[a]=b;}if(b<=H)ins[b]++;};
 for(auto[a,b]:pre)put(a,b);for(int j=0;base+j*q<=H;j++)for(auto[a,b]:per)put(base+j*q+a,base+j*q+b);
 for(int i=0;i<=H;i++)if(ins[i]!=1||outs[i]!=(i!=sink))return false;
 vector<int>mark(H+1);for(int k=0;k<=H;k++){if(mark[k])continue;int i=k;while(i>=0&&i<=H&&!mark[i]){mark[i]=k+1;i=full[i];}if(i>=0&&i<=H&&mark[i]==k+1){cycleissues++;return false;}}
 periodkeys.insert(hash);emitted++;largest=max(largest,q);
 cout<<"CAP "<<base<<" "<<q<<" "<<sink<<" "<<pre.size()<<" "<<per.size()<<" "<<winds.size();for(int w:winds)cout<<" "<<w;cout<<"\n";
 for(auto[a,b]:pre)cout<<a<<" "<<b<<"\n";for(auto[a,b]:per)cout<<a<<" "<<b<<"\n";cout<<flush;return emitted>=maxout;
}
int main(){int patterns,seed,cap,seconds,window,maxq,maxout,mode;cin>>patterns>>seed>>cap>>seconds>>window>>maxq>>maxout>>mode>>mobile;mt19937 rng(seed);
 for(int k=0;k<patterns;k++){int n;cin>>n;vector<int>d(abs(n));int den=n<0?2:1,m=0;for(int&v:d){cin>>v;m=max(m,abs(v));}if(2*m/den>63)continue;for(int s:{-1,1}){T t{0,{}};for(int q:d){int a=(m+s*q)/den,b=(m-s*q)/den;t.mask|=(U(1)<<(2*a))|(U(2)<<(2*b));t.es.emplace_back(a,b);}tiles.push_back(t);}}
 shuffle(tiles.begin(),tiles.end(),rng);dummy=tiles.size();if(mobile)tiles.push_back({1,{}});vector<int>opt[2];for(int k=0;k<(int)tiles.size();k++)for(int i=0;i<2;i++)if(tiles[k].mask&(U(1)<<i))opt[i].push_back(k);
 vector<vector<U>> supports(window);for(int b=0;b<window;b++)for(int h=0;h<dummy;h++)for(auto& t:vector<T>{tiles[h]})for(int sh=0;sh<=b/2;sh++)if(t.mask&(U(1)<<(b-2*sh)))supports[b].push_back(t.mask<<(2*sh));for(auto&a:supports)sort(a.begin(),a.end(),[](U a,U b){return pop(a)<pop(b);});
 auto feasible=[&](U m,bool used){int dead=0;for(int b=0;b<window;b++)if(!(m&(U(1)<<b))){bool ok=false;for(U t:supports[b])if(!(m&t)){ok=true;break;}if(!ok&&(used||b%2||++dead>1))return false;}return true;};
 struct Target{U m;int shift;vector<E> word;};vector<Target>targets;vector<U>uni;unordered_set<U,Hash> targetseen;
 if(auto path=getenv("UPPER_ORBIT_TARGETS")){ifstream fs(path);uint64_t lo,hi;int n;
  unordered_map<U,int,Hash> ident;for(int i=0;i<(int)tiles.size();i++)ident[tiles[i].mask]=i;
  while(fs>>lo>>hi>>n){U m=U(lo)|(U(hi)<<64);vector<E> word;for(int j=0;j<n;j++){int k,d;fs>>k>>d;T t{0,{}};for(int i=0;i<k;i++){int a,b;fs>>a>>b;t.es.emplace_back(a,b);t.mask|=(U(1)<<(2*a))|(U(2)<<(2*b));}
   int id;if(ident.count(t.mask))id=ident[t.mask];else{id=tiles.size();tiles.push_back(t);ident[t.mask]=id;}word.push_back({0,id,d});}
   if(targetseen.insert(m).second)uni.push_back(m);
   for(int h=0;h<5&&span(m)+h<64;h++)targets.push_back({(m<<(2*h))|((U(1)<<(2*h))-1),h,word});
  }}
 int possible=0,patched=0,recback=0;auto complete=[&](auto&& self,U gap,int off,bool need,int depth,vector<pair<int,int>>&parts)->bool{
  if(!gap)return !need;if(!depth)return false;while((gap&3)==0){gap>>=2;off++;}int b=(gap&1)?0:1;
  for(int t:opt[b]){if(t==dummy&&!need)continue;U m=tiles[t].mask;if((m&gap)!=m)continue;parts.emplace_back(t,off);if(self(self,gap^m,off,need&&t!=dummy,depth-1,parts))return true;parts.pop_back();}return false;};
 auto attempt=[&](int id){auto n=graph[id];for(auto&t:targets){if((n.m&t.m)!=n.m)continue;U gap=t.m^n.m;int spare=pop(gap);if(spare>37||spare%2==int(n.used))continue;possible++;vector<pair<int,int>> parts;if(!complete(complete,gap,0,!n.used,6,parts))continue;patched++;
  int last=id,h=graph.size();for(auto[v,d]:parts){graph.push_back({0,n.p,last,v,true,{},d});last=graph.size()-1;}int oldp=graph[last].p;graph[last].p=n.p+t.shift;inspect(last,t.word,maxq,maxout);graph[last].p=oldp;graph.resize(h);if(emitted>=maxout)break;}};
 unordered_map<U,int,Hash> visited[2][2];graph.reserve(cap+2000);U initial=U(!mobile);if(const char*z=getenv("UPPER_Q7_FIXED")){int offset=atoi(z);initialSink=offset+1;initial=U(1)<<(2*initialSink);for(auto[a,b]:vector<pair<int,int>>{{0,45},{18,27},{20,25},{24,21}}){a+=offset;b+=offset;fixedPre.emplace_back(a,b);initial|=(U(1)<<(2*a))|(U(2)<<(2*b));}}
 graph.push_back({initial,0,-1,-1,!mobile,{}});visited[!mobile][0][initial]=0;priority_queue<pair<double,int>>heap;heap.push({0,0});int repeats=0,maxp=0,expanded=0;auto start=chrono::steady_clock::now();
 while(!heap.empty() && (int)graph.size()<cap){if(!(expanded&127)&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds*.72)break;int id=heap.top().second;heap.pop();if(mode>=5 && !(expanded%23))savenear(id);if(mode>=6)mirrorjoin(id);if(emitted>=maxout)break;if(!(expanded%19))dumpstate(id);if(!targets.empty()){attempt(id);if(emitted>=maxout)break;}auto& n=graph[id];expanded++;
  Components tree(mode>=5?n.p+66:0);if(mode>=5){for(auto[a,b]:fixedPre)tree.link(a,b);for(int k=id;graph[k].prev>=0;){auto& v=graph[k];int base=graph[v.prev].p+v.extra;for(auto[a,b]:tiles[v.t].es)tree.link(base+a,base+b);k=v.prev;}}
  size_t hist=tree.hist.size();
  for(int t:opt[bool(n.m&1)]){if((t==dummy&&n.used)||(tiles[t].mask&n.m))continue;bool used=n.used||t==dummy;if(mode>=5){tree.rewind(hist);bool good=true;for(auto[a,b]:tiles[t].es)if(!tree.link(n.p+a,n.p+b)){good=false;break;}if(!good)continue;}U m=n.m|tiles[t].mask;int p=n.p;while((m&3)==3){m>>=2;p++;}auto& map=visited[used][p%2];auto z=map.find(m);int j;
   if(z==map.end()){if(!feasible(m,used))continue;j=graph.size();map[m]=j;graph.push_back({m,p,id,t,used,{}});double noise=double(rng())/rng.max();double score=mode==0?3*min(220,p)-0.2*span(m)+0.35*pop(m)+13*noise:mode==1?-span(m)-.25*(2*span(m)-pop(m))+12*noise:0.28*min(200,p)-0.55*span(m)+22*noise;if(mode>=3 && !uni.empty()){int close=128;for(U tg:uni)close=min(close,pop(tg^m));score=-2*close-0.15*span(m)+noise*(mode==3?14:30);}
   if(mode==7)score=-2.8*symdist(m)-0.13*span(m)+20*noise;heap.push({score,j});maxp=max(p,maxp);}
   else{j=z->second;repeats++;}
   n.out.push_back({j,t,p-n.p});
  }
 }
 vector<uint8_t>color(graph.size());vector<int>depth(graph.size(),-1);vector<int>vs;vector<E>edges;
 for(int pass=0;pass<8 && emitted<maxout;pass++){fill(color.begin(),color.end(),0);vs={0};edges.clear();vector<int>cur={0};color[0]=1;depth[0]=0;
  while(!vs.empty() && emitted<maxout){if(!(candidates&127)&&chrono::duration<double>(chrono::steady_clock::now()-start).count()>seconds)break;int u=vs.back();auto& v=graph[u];if(cur.back()==0)shuffle(v.out.begin(),v.out.end(),rng);
   if(cur.back()>=(int)v.out.size()){color[u]=2;vs.pop_back();cur.pop_back();if(!edges.empty())edges.pop_back();continue;}
   E e=v.out[cur.back()++];int j=e.to;if(color[j]==0){depth[j]=vs.size();color[j]=1;vs.push_back(j);edges.push_back(e);cur.push_back(0);}
   else if(color[j]==1){recback++;int d=depth[j];if((int)edges.size()-d>maxq+8)continue;vector<E> cc(edges.begin()+d,edges.end());cc.push_back(e);inspect(j,cc,maxq,maxout);}
  }
 }
 cout<<"END states="<<graph.size()<<" expanded="<<expanded<<" repeats="<<repeats<<" maxp="<<maxp<<" mirror_disjoint="<<mirrorDisjoint<<" mirror_unique="<<mirrorUnique<<" mirror_balanced="<<mirrorBalanced<<" backedges="<<recback<<" targets="<<targets.size()<<" compatible="<<possible<<" bridged="<<patched<<" cycles="<<candidates<<" nonzero="<<validwind<<" cap_cycles="<<cycleissues<<" accepted="<<emitted<<"\n";
}
