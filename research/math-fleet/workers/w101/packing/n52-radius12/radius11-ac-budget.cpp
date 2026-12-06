#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <random>
#include <vector>
using namespace std;
using U=uint64_t; constexpr int S=198,K=28,L=32;
struct Tile{int n,x,y,w,h;};
const Tile T[K]={{1,41,18,1,2},{4,146,96,4,5},{7,74,95,8,7},{11,0,0,12,11},{12,0,11,13,12},{16,41,0,17,16},{22,19,0,22,23},{25,173,172,25,26},{26,146,172,27,26},{27,124,31,27,28},{28,45,39,29,28},{31,124,0,32,31},{34,40,67,34,35},{36,119,59,37,36},{37,160,41,38,37},{40,0,67,40,41},{41,156,0,42,41},{42,156,78,42,43},{43,0,108,44,43},{44,0,23,45,44},{45,74,49,45,46},{46,48,151,46,47},{47,0,151,48,47},{48,76,0,48,49},{49,44,102,50,49},{50,94,95,51,50},{51,146,121,52,51},{52,94,145,52,53}};
const int M[4]={10,13,19,35};
int label(int i){return i<K?T[i].n:M[i-K];} int wt(int i){int n=label(i);return n*(n+1);} U bit(int i){return 1ULL<<i;} int low(U x){return __builtin_ctzll(x);} int pop(U x){return __builtin_popcountll(x);}
using Row=array<U,4>;using Board=array<Row,S>; int V[S][S],G,A[64]; U E[64]; Board B[64]; Row masks[S][54];
struct Opt{int i,x,y,w,h; U req;};struct Root{U need,block;int x,y;vector<Opt> opts;};vector<Root> roots;
struct Table{array<U,99> support{},clash{};array<bool,99> cover{};};vector<vector<Table>> tbl;
bool same(const Opt&a,const Opt&b){return a.i==b.i&&a.x==b.x&&a.y==b.y&&a.w==b.w&&a.h==b.h;}
bool overlap(const Opt&a,const Opt&b){return a.x<b.x+b.w&&b.x<a.x+a.w&&a.y<b.y+b.h&&b.y<a.y+a.h;}
bool covers(const Opt&a,const Root&b){return a.x<=b.x&&b.x<a.x+a.w&&a.y<=b.y&&b.y<a.y+a.h;}
bool fits(const Board&b,int x,int y,int w,int h){if(x<0||y<0||x+w>S||y+h>S)return false;auto&m=masks[x][w];for(int j=y;j<y+h;j++)for(int k=x/64;k<=(x+w-1)/64;k++)if((b[j][k]&m[k])!=m[k])return false;return true;}
void flip(Board&b,const Opt&p){auto&m=masks[p.x][p.w];for(int j=p.y;j<p.y+p.h;j++)for(int k=p.x/64;k<=(p.x+p.w-1)/64;k++)b[j][k]^=m[k];}
void init(){for(auto&r:V)fill(r,r+S,-1);for(int i=0;i<K;i++){auto t=T[i];assert(min(t.w,t.h)==t.n&&max(t.w,t.h)==t.n+1&&t.x>=0&&t.y>=0&&t.x+t.w<=S&&t.y+t.h<=S);A[i]=wt(i);for(int y=t.y;y<t.y+t.h;y++)for(int x=t.x;x<t.x+t.w;x++){assert(V[y][x]==-1);V[y][x]=i;}}
 auto own=[](int x,int y){return x<0||y<0||x>=S||y>=S?-2:V[y][x];};
 for(int y=0;y<S;y++)for(int x=0;x<S;x++)if(V[y][x]==-1){int g=K+G++;queue<pair<int,int>> q;q.push({x,y});V[y][x]=g;while(!q.empty()){auto[a,b]=q.front();q.pop();A[g]++;for(auto [dx,dy]:{pair<int,int>{1,0},{-1,0},{0,1},{0,-1}})if(own(a+dx,b+dy)==-1){V[b+dy][a+dx]=g;q.push({a+dx,b+dy});}}}
 assert(G==7);int sum=0;for(int i=K;i<K+G;i++)sum+=A[i];assert(sum==1932);for(int y=0;y<S;y++)for(int x=0;x<S;x++){int u=V[y][x];B[u][y][x/64]|=bit(x%64);for(auto [dx,dy]:{pair<int,int>{1,0},{0,1}}){int v=own(x+dx,y+dy);if(v>=0&&v!=u){E[u]|=bit(v);E[v]|=bit(u);}}}
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 for(int g=K;g<K+G;g++){vector<bool> reach(A[g]+1);reach[0]=true;vector<int> ok;for(int i=0;i<L;i++){int n=label(i);bool yes=false;for(int y=0;y<S&&!yes;y++)for(int x=0;x<S&&!yes;x++)for(int r=0;r<2;r++)if(fits(B[g],x,y,n+r,n+1-r))yes=true;if(yes){ok.push_back(n);for(int j=A[g];j>=wt(i);j--)reach[j]=reach[j]||reach[j-wt(i)];}}assert(!reach[A[g]]);sort(ok.begin(),ok.end());cerr<<"gap "<<A[g]<<" eligible";for(int n:ok)cerr<<' '<<n;cerr<<'\n';}
 for(int y=0;y<S;y++)for(int x=0;x<S;x++)for(int dy:{-1,1})for(int dx:{-1,1}){int c=V[y][x],a=own(x+dx,y),b=own(x,y+dy);if(a>=K||b>=K||a==c||b==c)continue;Root q{c<K?bit(c):0,(a>=0?bit(a):0)|(b>=0?bit(b):0),x,y,{}};for(int i=0;i<L;i++)for(int r=0;r<2;r++){int n=label(i),w=n+r,h=n+1-r,xx=dx==1?x-w+1:x,yy=dy==1?y-h+1:y;if(xx<0||yy<0||xx+w>S||yy+h>S)continue;U req=i<K?bit(i):0;for(int j=0;j<K;j++){auto t=T[j];if(xx<t.x+t.w&&xx+w>t.x&&yy<t.y+t.h&&yy+h>t.y)req|=bit(j);}if(!(req&q.block))q.opts.push_back({i,xx,yy,w,h,req});}assert(q.opts.size()<=64);roots.push_back(move(q));}
 assert(roots.size()==99);tbl.resize(99);for(int q=0;q<99;q++){tbl[q].resize(roots[q].opts.size());for(int j=0;j<(int)roots[q].opts.size();j++){auto&p=roots[q].opts[j];auto&t=tbl[q][j];for(int k=0;k<99;k++){t.cover[k]=covers(p,roots[k]);for(int l=0;l<(int)roots[k].opts.size();l++){auto&z=roots[k].opts[l];bool dis=p.i!=z.i&&!overlap(p,z);if(dis||same(p,z))t.support[k]|=bit(l);if(!dis)t.clash[k]|=bit(l);}}}}
 cerr<<"roots "<<roots.size()<<'\n';}
struct Active{int q;U m;};
int active(U R,Active*a){int len=0;for(int q=0;q<99;q++){auto&v=roots[q];if((R&v.need)!=v.need||(R&v.block))continue;U m=0;for(int j=0;j<(int)v.opts.size();j++)if((v.opts[j].req&R)==v.opts[j].req)m|=bit(j);if(!m)return -1;a[len++]={q,m};}return len;}
U oldnodes=0,acnodes=0,revise=0;bool ac(Active*a,int n){bool changed=true;while(changed){changed=false;for(int i=0;i<n;i++){U m=a[i].m;for(U todo=m;todo;todo&=todo-1){int j=low(todo);auto&t=tbl[a[i].q][j];for(int k=0;k<n;k++)if(k!=i&&!(t.support[a[k].q]&a[k].m)){m^=bit(j);break;}}if(!m)return false;if(m!=a[i].m){revise+=pop(a[i].m)-pop(m);a[i].m=m;changed=true;}}}return true;}
struct BudgetExceeded {}; U acLimit=~0ULL,dfsLimit=~0ULL;
bool rootdfs(Active*a,int n,bool useac){if(acnodes>=acLimit)throw BudgetExceeded{};(useac?acnodes:oldnodes)++;if(!n)return true;if(useac&&!ac(a,n))return false;int best=0;for(int i=1;i<n;i++)if(pop(a[i].m)<pop(a[best].m))best=i;for(U cand=a[best].m;cand;cand&=cand-1){auto&t=tbl[a[best].q][low(cand)];Active b[99];int m=0;bool ok=true;for(int i=0;i<n;i++){int q=a[i].q;if(t.cover[q])continue;U opts=a[i].m&~t.clash[q];if(!opts){ok=false;break;}b[m++]={q,opts};}if(ok&&rootdfs(b,m,useac))return true;}return false;}
Board board(U R){Board b{};U f=R|(((1ULL<<G)-1)<<K);while(f){int i=low(f);f&=f-1;for(int y=0;y<S;y++)for(int j=0;j<4;j++)b[y][j]|=B[i][y][j];}return b;}
U avail(U R){return R|(15ULL<<K);}
vector<Opt> ans;U nodes=0;
bool dfs(Board&b,U unused){if(nodes>=dfsLimit)throw BudgetExceeded{};nodes++;if(!unused){for(auto&r:b)for(U v:r)if(v)return false;return true;}vector<Opt>best;int bound=2*pop(unused)+1;for(int y=0;y<S;y++)for(int k=0;k<4;k++){U r=b[y][k];if(!r)continue;U left=(r<<1)|(k?b[y][k-1]>>63:0),right=(r>>1)|(k<3?b[y][k+1]<<63:0);for(int dy:{-1,1})for(int dx:{-1,1}){int yy=y+dy;U vert=yy>=0&&yy<S?b[yy][k]:0;for(U cs=r&~(dx==1?right:left)&~vert;cs;cs&=cs-1){int x=k*64+low(cs);vector<Opt>opts;for(U todo=unused;todo;todo&=todo-1){int i=low(todo),n=label(i);for(int rot=0;rot<2;rot++){int w=n+rot,h=n+1-rot,xx=dx==1?x-w+1:x,top=dy==1?y-h+1:y;if(fits(b,xx,top,w,h))opts.push_back({i,xx,top,w,h,0});}}if(opts.empty())return false;if((int)opts.size()<bound){bound=opts.size();best=move(opts);}}}}assert(!best.empty());for(auto p:best){flip(b,p);ans.push_back(p);if(dfs(b,unused^bit(p.i)))return true;ans.pop_back();flip(b,p);}return false;}
// Exact area partition of connected components. It is safe to omit this filter.
U all=0,hit=0,corner=0,rootpass=0,success=0;void check(U R){all++;for(int g=K;g<K+G;g++)if(!(E[g]&R))return;hit++;Active a[99];int n=active(R,a);if(n<0)return;corner++;if(!rootdfs(a,n,true))return;rootpass++;auto b=board(R);ans.clear();if(dfs(b,avail(R))){success++;cout<<"FOUND mask="<<R<<'\n';for(auto p:ans)cout<<"tile "<<label(p.i)<<' '<<p.x<<' '<<p.y<<' '<<p.w<<' '<<p.h<<'\n';cout.flush();}}
U choose(int n,int k){if(k<0||n<k)return 0;U v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;}
void enumerate(int i,int k,U R){if(!k){check(R);return;}for(int j=i;j<=K-k;j++)enumerate(j+1,k-1,R|bit(j));}
void report(int r,int j,int lo,int hi){cout<<"radius="<<r<<" first="<<j<<" second=["<<lo<<","<<hi<<") all="<<all<<" hit="<<hit<<" corner="<<corner<<" rootpass="<<rootpass<<" acnodes="<<acnodes<<" revise="<<revise<<" nodes="<<nodes<<" success="<<success<<endl;}
int main(int argc,char**argv){init();if(argc==2&&string(argv[1])=="control"){mt19937 rng(728102);int yes=0,no=0;auto test=[&](U R){Active a[99],b[99];int n=active(R,a);if(n<0){no++;return;}copy(a,a+n,b);bool x=rootdfs(a,n,false),y=rootdfs(b,n,true);assert(x==y);if(x)yes++;else no++;};for(int r=6;r<=11;r++)for(int t=0;t<100;t++){array<int,K> seq;for(int i=0;i<K;i++)seq[i]=i;shuffle(seq.begin(),seq.end(),rng);U R=0;for(int i=0;i<r;i++)R|=bit(seq[i]);test(R);}for(U R:{34880112u,35002992u,51423856u,58763888u,51546736u,35066480u,58778224u,58827376u,51561072u,51610224u,52068976u,58779760u})test(R);cout<<"controls="<<yes+no<<" positive="<<yes<<" negative="<<no<<" oldnodes="<<oldnodes<<" acnodes="<<acnodes<<" mismatch=0\n";return 0;}
 assert(argc==5);int r=stoi(argv[1]),j=stoi(argv[2]),lo=stoi(argv[3]),hi=stoi(argv[4]);assert(r>=2&&r<=15&&j>=0&&j<K-r+1&&j<lo&&lo<hi&&hi<=K-r+2);U expected=0;for(int k=lo;k<hi;k++){enumerate(k+1,r-2,bit(j)|bit(k));expected+=choose(K-k-1,r-2);assert(all==expected);report(r,j,lo,k+1);} }
