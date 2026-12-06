#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <vector>
#include <map>
using namespace std;
constexpr int S=198,K=28;
struct Tile{int n,x,y,w,h;};
const Tile T[K]={{1,41,18,1,2},{4,146,96,4,5},{7,74,95,8,7},{11,0,0,12,11},{12,0,11,13,12},{16,41,0,17,16},{22,19,0,22,23},{25,173,172,25,26},{26,146,172,27,26},{27,124,31,27,28},{28,45,39,29,28},{31,124,0,32,31},{34,40,67,34,35},{36,119,59,37,36},{37,160,41,38,37},{40,0,67,40,41},{41,156,0,42,41},{42,156,78,42,43},{43,0,108,44,43},{44,0,23,45,44},{45,74,49,45,46},{46,48,151,46,47},{47,0,151,48,47},{48,76,0,48,49},{49,44,102,50,49},{50,94,95,51,50},{51,146,121,52,51},{52,94,145,52,53}};
const int M[4]={10,13,19,35};
using Row=array<uint64_t,4>;using Board=array<Row,S>;
int V[S][S],A[64],G;uint64_t E[64];Board B[64]; Row masks[S][54];
uint64_t all=0,hit=0,corner=0,area=0,nodes=0,success=0;
int low(uint64_t x){return __builtin_ctzll(x);} uint64_t bit(int i){return 1ULL<<i;} int wt(int n){return n*(n+1);}
bool fits(const Board&b,const Row&m,int y,int h,int first,int last){for(int j=y;j<y+h;j++)for(int k=first;k<=last;k++)if((b[j][k]&m[k])!=m[k])return false;return true;}
void flip(Board&b,const Row&m,int y,int h,int first,int last){for(int j=y;j<y+h;j++)for(int k=first;k<=last;k++)b[j][k]^=m[k];}
struct Rule{uint32_t need,blocked; vector<uint32_t> opts; int x,y,dx,dy;};
vector<Rule> rules;
struct RCOption {uint32_t req; int label,x,y,w,h;};
struct RC {uint32_t need,blocked; int x,y; vector<RCOption> opts;};
vector<RC> roots;
uint64_t rootpass=0,rootnodes=0;
bool overlap(const RCOption&a,const RCOption&b){return a.x<b.x+b.w&&b.x<a.x+a.w&&a.y<b.y+b.h&&b.y<a.y+a.h;}
bool covers(const RCOption&a,const RC&c){return a.x<=c.x&&c.x<a.x+a.w&&a.y<=c.y&&c.y<a.y+a.h;}
// The chosen placements need only cover the initial constrained corner cells.
// They must use distinct labels and have disjoint interiors. This is necessary,
// not sufficient, for a complete repair. No geometric area filter is assumed.
struct Active {int q; uint64_t mask;};
struct Tables {array<uint64_t,99> clash{}; array<bool,99> cover{};};
vector<vector<Tables>> tables;
void make_tables(){assert(roots.size()==99);tables.resize(roots.size());for(int i=0;i<(int)roots.size();i++){auto &q=roots[i];assert(q.opts.size()<=64);tables[i].resize(q.opts.size());for(int j=0;j<(int)q.opts.size();j++){auto &p=q.opts[j];auto &t=tables[i][j];for(int k=0;k<(int)roots.size();k++){auto &v=roots[k];t.cover[k]=covers(p,v);if(t.cover[k])continue;for(int l=0;l<(int)v.opts.size();l++){auto &w=v.opts[l];if(p.label==w.label||overlap(p,w))t.clash[k]|=bit(l);}}}}}
bool root_dfs(const Active *a,int len){rootnodes++;if(!len)return true;int best=0,n=65;for(int i=0;i<len;i++){int c=__builtin_popcountll(a[i].mask);if(c<n){best=i;n=c;if(n==1)break;}}assert(n>0);uint64_t cand=a[best].mask;while(cand){int j=low(cand);cand^=bit(j);auto&t=tables[a[best].q][j];Active next[99];int m=0;bool ok=true;for(int i=0;i<len;i++){int q=a[i].q;if(t.cover[q])continue;uint64_t mask=a[i].mask&~t.clash[q];if(!mask){ok=false;break;}next[m++]={q,mask};}if(ok&&root_dfs(next,m))return true;}return false;}
bool root_ok(uint32_t R){Active a[99];int len=0;for(int i=0;i<(int)roots.size();i++){auto&q=roots[i];if((R&q.need)!=q.need||(R&q.blocked))continue;uint64_t mask=0;for(int j=0;j<(int)q.opts.size();j++)if((q.opts[j].req&R)==q.opts[j].req)mask|=bit(j);if(!mask)return false;a[len++]={i,mask};}return root_dfs(a,len);}

void init(){
 for(auto&r:V)fill(r,r+S,-1);
 for(int i=0;i<K;i++){auto t=T[i];assert(min(t.w,t.h)==t.n&&max(t.w,t.h)==t.n+1&&t.x>=0&&t.y>=0&&t.x+t.w<=S&&t.y+t.h<=S);A[i]=wt(t.n);for(int y=t.y;y<t.y+t.h;y++)for(int x=t.x;x<t.x+t.w;x++){assert(V[y][x]==-1);V[y][x]=i;}}
 const int dx[]={1,-1,0,0},dy[]={0,0,1,-1};for(int y=0;y<S;y++)for(int x=0;x<S;x++)if(V[y][x]==-1){int v=K+G++;assert(v<64);queue<pair<int,int>>q;q.push({x,y});V[y][x]=v;while(!q.empty()){auto[a,b]=q.front();q.pop();A[v]++;for(int i=0;i<4;i++){int c=a+dx[i],d=b+dy[i];if(c>=0&&c<S&&d>=0&&d<S&&V[d][c]==-1){V[d][c]=v;q.push({c,d});}}}}
 assert(G==7);int sum=0;for(int i=K;i<K+G;i++)sum+=A[i];assert(sum==1932);for(int y=0;y<S;y++)for(int x=0;x<S;x++){B[V[y][x]][y][x/64]|=bit(x%64);for(int i=0;i<2;i++){int a=x+(i==0),b=y+(i==1);if(a<S&&b<S){int u=V[y][x],v=V[b][a];if(u!=v){E[u]|=bit(v);E[v]|=bit(u);}}}}
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 // Independent all-label gap audit: every fitting label, including distant movable ones.
 for(int g=K;g<K+G;g++){vector<int> eligible;for(int i=0;i<K+4;i++){int n=i<K?T[i].n:M[i-K];bool ok=false;for(int y=0;y<S&&!ok;y++)for(int x=0;x<S&&!ok;x++)for(int rot=0;rot<2;rot++){int w=n+rot,h=n+1-rot;if(x+w<=S&&y+h<=S&&fits(B[g],masks[x][w],y,h,x/64,(x+w-1)/64))ok=true;}if(ok)eligible.push_back(n);}vector<bool> reachable(A[g]+1);reachable[0]=true;for(int n:eligible)for(int j=A[g];j>=wt(n);j--)reachable[j]=reachable[j]||reachable[j-wt(n)];assert(!reachable[A[g]]);cerr<<"gap "<<A[g]<<" eligible";sort(eligible.begin(),eligible.end());for(int n:eligible)cerr<<' '<<n;cerr<<'\n';}
 // A constraint activates iff its center is free and its two perpendicular
 // neighbors are blocked. Exterior is always blocked; initially uncovered
 // cells are always free. Each option is the exact set of original labels
 // that must be removed for that rectangle to be available and fit.
 auto owner=[](int x,int y){return x<0||x>=S||y<0||y>=S?-1:V[y][x];};
 for(int y=0;y<S;y++)for(int x=0;x<S;x++)for(int dy=0;dy<2;dy++)for(int dx=0;dx<2;dx++){
  int c=V[y][x],a=owner(x+(dx?1:-1),y),b=owner(x,y+(dy?1:-1));
  if(a>=K||b>=K||a==c||b==c)continue;
  uint32_t need=c<K?bit(c):0, blocked=(a>=0?bit(a):0)|(b>=0?bit(b):0);
  vector<uint32_t> opts; vector<RCOption> rcopts;
  for(int i=0;i<K+4;i++){int n=i<K?T[i].n:M[i-K];for(int rot=0;rot<2;rot++){
   int w=n+rot,h=n+1-rot,xx=dx?x-w+1:x,top=dy?y-h+1:y;
   if(xx<0||top<0||xx+w>S||top+h>S)continue;
   uint32_t req=i<K?bit(i):0;
   for(int j=0;j<K;j++){auto t=T[j];if(xx<t.x+t.w&&xx+w>t.x&&top<t.y+t.h&&top+h>t.y)req|=bit(j);}
   if(req&blocked)continue;
   rcopts.push_back({req,i,xx,top,w,h});
   req &= ~need; // center is already required free by activation
   bool dominated=false;for(auto p:opts)if((p&req)==p){dominated=true;break;}if(dominated)continue;
   opts.erase(remove_if(opts.begin(),opts.end(),[&](auto p){return (p&req)==req;}),opts.end());opts.push_back(req);
  }}
  roots.push_back({need,blocked,x,y,move(rcopts)});
  if(find(opts.begin(),opts.end(),0)!=opts.end())continue;
  rules.push_back({need,blocked,move(opts),x,y,dx,dy});
 }
 sort(rules.begin(),rules.end(),[](auto&a,auto&b){if(a.need!=b.need)return !a.need||(b.need&&a.need<b.need);return a.opts.size()<b.opts.size();});
 make_tables();
 cerr<<"root constraints "<<roots.size()<<" rules "<<rules.size()<<'\n';
}
bool corner_ok(uint32_t R){for(auto &q:rules){if((R&q.need)!=q.need||(R&q.blocked))continue;bool ok=false;for(auto p:q.opts)if((p&R)==p){ok=true;break;}if(!ok)return false;}return true;}
bool alloc(const vector<vector<int>>&c,int i,int used,int full){if(i==(int)c.size())return used==full;for(int m:c[i])if(!(m&used)&&alloc(c,i+1,m|used,full))return true;return false;}
bool area_ok(uint64_t R,const vector<int>&ids){uint64_t todo=R|(((1ULL<<G)-1)<<K);vector<int>sizes;while(todo){uint64_t front=todo&-todo;todo^=front;int s=0;while(front){int v=low(front);front^=bit(v);s+=A[v];uint64_t more=todo&E[v];todo^=more;front|=more;}sizes.push_back(s);}if(sizes.size()==1)return true;int lim=1<<ids.size();vector<int>sums(lim);for(int m=1;m<lim;m++){int i=low(m);sums[m]=sums[m^bit(i)]+wt(ids[i]);}vector<vector<int>>c;for(int s:sizes){vector<int>v;for(int m=1;m<lim;m++)if(sums[m]==s)v.push_back(m);if(v.empty())return false;c.push_back(move(v));}sort(c.begin(),c.end(),[](auto&a,auto&b){return a.size()<b.size();});return alloc(c,0,0,lim-1);}
vector<Tile>ans;
struct Place{int i,x,y,w,h;};
bool dfs(Board&b,const vector<int>&ids,int unused){nodes++;if(!unused){for(auto&r:b)for(auto v:r)if(v)return false;return true;}vector<Place> best;int bound=2*__builtin_popcount((unsigned)unused)+1;
 for(int y=0;y<S;y++)for(int k=0;k<4;k++){uint64_t r=b[y][k];if(!r)continue;uint64_t left=(r<<1)|(k?b[y][k-1]>>63:0),right=(r>>1)|(k<3?b[y][k+1]<<63:0);for(int dy=0;dy<2;dy++)for(int dx=0;dx<2;dx++){int yy=y+(dy?1:-1);uint64_t vert=yy>=0&&yy<S?b[yy][k]:0;uint64_t cs=r&~(dx?right:left)&~vert;while(cs){int x=64*k+low(cs);cs&=cs-1;vector<Place>opts;for(int i=ids.size()-1;i>=0;i--)if(unused>>i&1){int n=ids[i];for(int rot=0;rot<2;rot++){int w=n+rot,h=n+1-rot,xx=dx?x-w+1:x,top=dy?y-h+1:y;if(xx<0||top<0||xx+w>S||top+h>S)continue;const Row&m=masks[xx][w];if(fits(b,m,top,h,xx/64,(xx+w-1)/64))opts.push_back({i,xx,top,w,h});}}if(opts.empty())return false;if((int)opts.size()<bound){bound=opts.size();best=move(opts);}}}}
 assert(!best.empty());for(auto p:best){const Row&m=masks[p.x][p.w];int first=p.x/64,last=(p.x+p.w-1)/64;flip(b,m,p.y,p.h,first,last);ans.push_back({ids[p.i],p.x,p.y,p.w,p.h});if(dfs(b,ids,unused^(1<<p.i)))return true;ans.pop_back();flip(b,m,p.y,p.h,first,last);}return false;}
Board board(uint64_t R){uint64_t free=R|(((1ULL<<G)-1)<<K);Board b{};while(free){int i=low(free);free^=bit(i);for(int y=0;y<S;y++)for(int k=0;k<4;k++)b[y][k]|=B[i][y][k];}return b;}
vector<int> labels(uint64_t R){vector<int>ids(M,M+4);for(int i=0;i<K;i++)if(R&bit(i))ids.push_back(T[i].n);return ids;}
// Independent cellwise check for the corner predicate. No precomputed mask rules.
bool slow_corner(uint64_t R){auto b=board(R);auto ids=labels(R);auto free=[&](int x,int y){return x>=0&&x<S&&y>=0&&y<S&&(b[y][x/64]&bit(x%64));};for(int y=0;y<S;y++)for(int x=0;x<S;x++)if(free(x,y))for(int dx=0;dx<2;dx++)for(int dy=0;dy<2;dy++)if(!free(x+(dx?1:-1),y)&&!free(x,y+(dy?1:-1))){bool ok=false;for(int n:ids)for(int rot=0;rot<2;rot++){int w=n+rot,h=n+1-rot,xx=dx?x-w+1:x,top=dy?y-h+1:y;if(xx>=0&&top>=0&&xx+w<=S&&top+h<=S&&fits(b,masks[xx][w],top,h,xx/64,(xx+w-1)/64))ok=true;}if(!ok)return false;}return true;}
void check(uint64_t R){all++;for(int g=K;g<K+G;g++)if(!(E[g]&R))return;hit++;if(!corner_ok(R))return;corner++;if(!root_ok(R))return;rootpass++;auto ids=labels(R);if(!area_ok(R,ids))return;area++;auto b=board(R);ans.clear();bool ok=dfs(b,ids,(1<<ids.size())-1);if(ok){success++;cout<<"FOUND";for(int i=0;i<K;i++)if(R&bit(i))cout<<' '<<T[i].n;cout<<endl;for(auto t:ans)cout<<"tile "<<t.n<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<endl;}}
void enumerate(int i,int k,uint64_t R){if(!k){check(R);return;}for(int j=i;j<=K-k;j++)enumerate(j+1,k-1,R|bit(j));}
uint64_t choose(int n,int k){uint64_t v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;}
int main(int argc,char**argv){init();int r=argc>1?stoi(argv[1]):10;if(r==0){uint64_t s=123456789;int yes=0;for(int j=0;j<10000;j++){s^=s<<13;s^=s>>7;s^=s<<17;uint32_t R=s&((1u<<K)-1);bool a=corner_ok(R),b=slow_corner(R);assert(a==b);yes+=a;}cout<<"controls 10000 positives "<<yes<<" mismatches 0\n";return 0;}assert(r>=1&&r<=15);int lo=argc>2?stoi(argv[2]):0,hi=argc>3?stoi(argv[3]):K-r+1;assert(0<=lo&&lo<=hi&&hi<=K-r+1);uint64_t expected=0;for(int j=lo;j<hi;j++){enumerate(j+1,r-1,bit(j));expected+=choose(K-j-1,r-1);assert(all==expected);cout<<"radius="<<r<<" first="<<j<<" all="<<all<<" hit="<<hit<<" corner="<<corner<<" rootpass="<<rootpass<<" rootnodes="<<rootnodes<<" area="<<area<<" nodes="<<nodes<<" success="<<success<<endl;}}
