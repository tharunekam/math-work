// Fixed N52 continuation of b5be6054e75e152000e157f683f6b195a4fe5a92.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;
constexpr int S=198,K=28;
struct Tile{int n,x,y,w,h;};
const Tile T[K]={{1,41,18,1,2},{4,146,96,4,5},{7,74,95,8,7},{11,0,0,12,11},{12,0,11,13,12},{16,41,0,17,16},{22,19,0,22,23},{25,173,172,25,26},{26,146,172,27,26},{27,124,31,27,28},{28,45,39,29,28},{31,124,0,32,31},{34,40,67,34,35},{36,119,59,37,36},{37,160,41,38,37},{40,0,67,40,41},{41,156,0,42,41},{42,156,78,42,43},{43,0,108,44,43},{44,0,23,45,44},{45,74,49,45,46},{46,48,151,46,47},{47,0,151,48,47},{48,76,0,48,49},{49,44,102,50,49},{50,94,95,51,50},{51,146,121,52,51},{52,94,145,52,53}};
const int M[4]={10,13,19,35};
using Row=array<uint64_t,4>;using Board=array<Row,S>;
int V[S][S],A[64],G;uint64_t E[64];Board B[64]; Row masks[S][54];
uint64_t all=0,hit=0,area=0,nodes=0,success=0;
int low(uint64_t x){return __builtin_ctzll(x);} uint64_t bit(int i){return 1ULL<<i;} int wt(int n){return n*(n+1);}
void init(){
 for(auto&r:V)fill(r,r+S,-1);
 for(int i=0;i<K;i++){auto t=T[i];assert(min(t.w,t.h)==t.n&&max(t.w,t.h)==t.n+1&&t.x>=0&&t.y>=0&&t.x+t.w<=S&&t.y+t.h<=S);A[i]=wt(t.n);for(int y=t.y;y<t.y+t.h;y++)for(int x=t.x;x<t.x+t.w;x++){assert(V[y][x]==-1);V[y][x]=i;}}
 const int dx[]={1,-1,0,0},dy[]={0,0,1,-1};for(int y=0;y<S;y++)for(int x=0;x<S;x++)if(V[y][x]==-1){int v=K+G++;assert(v<64);queue<pair<int,int>>q;q.push({x,y});V[y][x]=v;while(!q.empty()){auto[a,b]=q.front();q.pop();A[v]++;for(int i=0;i<4;i++){int c=a+dx[i],d=b+dy[i];if(c>=0&&c<S&&d>=0&&d<S&&V[d][c]==-1){V[d][c]=v;q.push({c,d});}}}}
 assert(G==7);int sum=0;for(int i=K;i<K+G;i++)sum+=A[i];assert(sum==1932);for(int y=0;y<S;y++)for(int x=0;x<S;x++){B[V[y][x]][y][x/64]|=bit(x%64);for(int i=0;i<2;i++){int a=x+(i==0),b=y+(i==1);if(a<S&&b<S){int u=V[y][x],v=V[b][a];if(u!=v){E[u]|=bit(v);E[v]|=bit(u);}}}}
 for(int g=K;g<K+G;g++)for(int m=0;m<16;m++){int s=0;for(int i=0;i<4;i++)if(m>>i&1)s+=wt(M[i]);assert(s!=A[g]);}
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
}
bool alloc(const vector<vector<int>>&c,int i,int used,int full){if(i==(int)c.size())return used==full;for(int m:c[i])if(!(m&used)&&alloc(c,i+1,m|used,full))return true;return false;}
bool area_ok(uint64_t R,const vector<int>&ids){uint64_t todo=R|(((1ULL<<G)-1)<<K);vector<int>sizes;while(todo){uint64_t front=todo&-todo;todo^=front;int s=0;while(front){int v=low(front);front^=bit(v);s+=A[v];uint64_t more=todo&E[v];todo^=more;front|=more;}sizes.push_back(s);}if(sizes.size()==1)return true;int lim=1<<ids.size();vector<int>sums(lim);for(int m=1;m<lim;m++){int i=low(m);sums[m]=sums[m^bit(i)]+wt(ids[i]);}vector<vector<int>>c;for(int s:sizes){vector<int>v;for(int m=1;m<lim;m++)if(sums[m]==s)v.push_back(m);if(v.empty())return false;c.push_back(move(v));}sort(c.begin(),c.end(),[](auto&a,auto&b){return a.size()<b.size();});return alloc(c,0,0,lim-1);}
bool fits(const Board&b,const Row&m,int y,int h,int first,int last){for(int j=y;j<y+h;j++)for(int k=first;k<=last;k++)if((b[j][k]&m[k])!=m[k])return false;return true;}
void flip(Board&b,const Row&m,int y,int h,int first,int last){for(int j=y;j<y+h;j++)for(int k=first;k<=last;k++)b[j][k]^=m[k];}
vector<Tile>ans;
// Every free cell with two blocked perpendicular neighbours must be a
// corresponding rectangle corner. Enumerate every possible rectangle at
// that corner; choose the corner with fewest placements (exact MRV).
struct Place{int i,x,y,w,h;};
bool dfs(Board&b,const vector<int>&ids,int unused,int start=0){
 (void)start; nodes++; if(!unused){for(auto&r:b)for(auto v:r)if(v)return false;return true;}
 vector<Place> best; int bound=2*__builtin_popcount((unsigned)unused)+1;
 for(int y=0;y<S;y++)for(int k=0;k<4;k++){
  uint64_t r=b[y][k]; if(!r)continue;
  uint64_t left=(r<<1)|(k?b[y][k-1]>>63:0), right=(r>>1)|(k<3?b[y][k+1]<<63:0);
  for(int dy=0;dy<2;dy++)for(int dx=0;dx<2;dx++){
   int yy=y+(dy?1:-1);uint64_t vert=yy>=0&&yy<S?b[yy][k]:0;
   uint64_t cs=r & ~(dx?right:left) & ~vert;
   while(cs){int x=64*k+low(cs);cs&=cs-1;vector<Place> opts;
    for(int i=ids.size()-1;i>=0;i--)if(unused>>i&1){int n=ids[i];for(int rot=0;rot<2;rot++){
     int w=n+rot,h=n+1-rot,xx=dx?x-w+1:x,top=dy?y-h+1:y;
     if(xx<0||top<0||xx+w>S||top+h>S)continue;
     const Row&m=masks[xx][w];if(fits(b,m,top,h,xx/64,(xx+w-1)/64))opts.push_back({i,xx,top,w,h});
    }}
    if(opts.empty())return false;
    if((int)opts.size()<bound){bound=opts.size();best=move(opts);}
   }
  }
 }
 assert(!best.empty());
 for(auto p:best){const Row&m=masks[p.x][p.w];int first=p.x/64,last=(p.x+p.w-1)/64;
  flip(b,m,p.y,p.h,first,last);ans.push_back({ids[p.i],p.x,p.y,p.w,p.h});
  if(dfs(b,ids,unused^(1<<p.i)))return true;
  ans.pop_back();flip(b,m,p.y,p.h,first,last);
 }
 return false;
}
void check(uint64_t R){all++;for(int g=K;g<K+G;g++)if(!(E[g]&R))return;hit++;vector<int>ids(M,M+4);for(int i=0;i<K;i++)if(R&bit(i))ids.push_back(T[i].n);if(!area_ok(R,ids))return;area++;uint64_t free=R|(((1ULL<<G)-1)<<K);Board b{};while(free){int i=low(free);free^=bit(i);for(int y=0;y<S;y++)for(int k=0;k<4;k++)b[y][k]|=B[i][y][k];}ans.clear();bool ok=dfs(b,ids,(1<<ids.size())-1);if(ok){success++;cout<<"FOUND";for(int i=0;i<K;i++)if(R&bit(i))cout<<' '<<T[i].n;cout<<endl;for(auto t:ans)cout<<"tile "<<t.n<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<endl;}}
void enumerate(int i,int k,uint64_t R){if(!k){check(R);return;}for(int j=i;j<=K-k;j++)enumerate(j+1,k-1,R|bit(j));}
uint64_t choose(int n,int k){uint64_t v=1;for(int i=1;i<=k;i++)v=v*(n-i+1)/i;return v;}
int main(int argc,char**argv){int r=argc>1?stoi(argv[1]):8;assert(r>=1&&r<=9);init();int lo=argc>2?stoi(argv[2]):0,hi=argc>3?stoi(argv[3]):K-r+1;assert(0<=lo&&lo<=hi&&hi<=K-r+1);uint64_t expected=0;for(int j=lo;j<hi;j++){enumerate(j+1,r-1,bit(j));expected+=choose(K-j-1,r-1);assert(all==expected);cout<<"radius="<<r<<" first="<<j<<" all="<<all<<" hit="<<hit<<" area="<<area<<" nodes="<<nodes<<" success="<<success<<endl;}}
