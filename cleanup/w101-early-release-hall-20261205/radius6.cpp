// Exact radius-six local repair of the fixed N52 198-square assignment.
// Prior radius <=5: 7079b0e5682b49439c7a4f2d50b3f206dd6acb4e.
// Input coordinates from that pinned source, ultimately aae9f75a77ae3318123842433413e204ed9d7cc9.
// Compile: g++ -O3 -std=c++17 radius6.cpp -o radius6 && ./radius6
// Scope: keep the 102-square and original board assignment fixed.
// Move exactly six of 28 previously placed oblongs, add 10,13,19,35.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <queue>
#include <vector>
using namespace std;
constexpr int S=198, K=28;
struct Tile {int n,x,y,w,h;};
const Tile T[K]={{1,41,18,1,2},{4,146,96,4,5},{7,74,95,8,7},{11,0,0,12,11},{12,0,11,13,12},{16,41,0,17,16},{22,19,0,22,23},{25,173,172,25,26},{26,146,172,27,26},{27,124,31,27,28},{28,45,39,29,28},{31,124,0,32,31},{34,40,67,34,35},{36,119,59,37,36},{37,160,41,38,37},{40,0,67,40,41},{41,156,0,42,41},{42,156,78,42,43},{43,0,108,44,43},{44,0,23,45,44},{45,74,49,45,46},{46,48,151,46,47},{47,0,151,48,47},{48,76,0,48,49},{49,44,102,50,49},{50,94,95,51,50},{51,146,121,52,51},{52,94,145,52,53}};
const int M[4]={10,13,19,35};
int V[S][S], A[64], G; uint64_t E[64];
int P[S+1][S+1], D[S+1][S+1];
using Row= array<uint64_t,4>;
using Board=array<Row,S>;
uint64_t all=0,hit=0,area=0,nofit=0,uncovered=0,exact=0,nodes=0,success=0;
int pop(uint64_t x){return __builtin_ctzll(x);}
int wt(int n){return n*(n+1);}
uint64_t bit(int x){return 1ULL<<x;}
void init(){
 for(auto &r:V)fill(r,r+S,-1);
 for(int i=0;i<K;i++){auto t=T[i];assert(min(t.w,t.h)==t.n&&max(t.w,t.h)==t.n+1&&t.x+t.w<=S&&t.y+t.h<=S);A[i]=wt(t.n);for(int y=t.y;y<t.y+t.h;y++)for(int x=t.x;x<t.x+t.w;x++){assert(V[y][x]==-1);V[y][x]=i;}}
 const int dx[]={1,-1,0,0},dy[]={0,0,1,-1};
 for(int y=0;y<S;y++)for(int x=0;x<S;x++)if(V[y][x]==-1){int v=K+G++;assert(v<64);queue<pair<int,int>> q;q.push({x,y});V[y][x]=v;while(!q.empty()){auto [a,b]=q.front();q.pop();A[v]++;for(int i=0;i<4;i++){int c=a+dx[i],d=b+dy[i];if(c>=0&&c<S&&d>=0&&d<S&&V[d][c]==-1){V[d][c]=v;q.push({c,d});}}}}
 assert(G==7);int sum=0;for(int i=K;i<K+G;i++)sum+=A[i];assert(sum==1932);
 for(int y=0;y<S;y++)for(int x=0;x<S;x++)for(int i=0;i<2;i++){int a=x+(i==0),b=y+(i==1);if(a<S&&b<S){int u=V[y][x],v=V[b][a];if(u!=v){E[u]|=bit(v);E[v]|=bit(u);}}}
 // No isolated untouched original gap can contain exactly a subset of the missing rectangles.
 for(int g=K;g<K+G;g++)for(int m=0;m<16;m++){int s=0;for(int i=0;i<4;i++)if(m>>i&1)s+=wt(M[i]);assert(s!=A[g]);}
}
bool alloc(const vector<vector<int>>& choices,int i,int used){if(i==(int)choices.size())return used==1023;for(int m:choices[i])if(!(m&used)&&alloc(choices,i+1,m|used))return true;return false;}
bool area_ok(uint64_t R,const vector<int>& ids){
 uint64_t todo=R|(((1ULL<<G)-1)<<K);vector<int> sizes;
 while(todo){uint64_t front=todo&-todo;todo^=front;int s=0;while(front){int v=pop(front);front^=bit(v);s+=A[v];uint64_t more=todo&E[v];todo^=more;front|=more;}sizes.push_back(s);}
 int sums[1024]={0};for(int m=1;m<1024;m++){int i=pop(m);sums[m]=sums[m^bit(i)]+wt(ids[i]);}
 vector<vector<int>> choices;for(int s:sizes){vector<int> c;for(int m=1;m<1024;m++)if(sums[m]==s)c.push_back(m);if(c.empty())return false;choices.push_back(move(c));}
 sort(choices.begin(),choices.end(),[](auto &a,auto &b){return a.size()<b.size();});return alloc(choices,0,0);
}
Row mask(int x,int w){Row m{};for(int i=x;i<x+w;i++)m[i/64]|=bit(i%64);return m;}
bool fits(const Board& b,const Row&m,int y,int h){for(int j=y;j<y+h;j++)for(int k=0;k<4;k++)if((b[j][k]&m[k])!=m[k])return false;return true;}
void flip(Board& b,const Row&m,int y,int h){for(int j=y;j<y+h;j++)for(int k=0;k<4;k++)b[j][k]^=m[k];}
vector<Tile> ans;
bool dfs(Board& b,const vector<int>&ids,int unused,int start=0){nodes++;int y=start,x=-1;for(;y<S;y++){for(int k=0;k<4;k++)if(b[y][k]){x=64*k+pop(b[y][k]);break;}if(x>=0)break;}if(x<0)return unused==0;if(!unused)return false;for(int i=9;i>=0;i--)if(unused>>i&1){int n=ids[i];for(int rot=0;rot<2;rot++){int w=n+rot,h=n+1-rot;if(x+w>S||y+h>S)continue;Row m=mask(x,w);if(!fits(b,m,y,h))continue;flip(b,m,y,h);ans.push_back({n,x,y,w,h});if(dfs(b,ids,unused^(1<<i),y))return true;ans.pop_back();flip(b,m,y,h);}}return false;}
void check(uint64_t R){all++;for(int g=K;g<K+G;g++)if(!(E[g]&R))return;hit++;vector<int> ids(M,M+4);for(int i=0;i<K;i++)if(R&bit(i))ids.push_back(T[i].n);assert(ids.size()==10);if(!area_ok(R,ids))return;area++;
 uint64_t free=R|(((1ULL<<G)-1)<<K);Board b{};
 for(int y=0;y<S;y++)for(int x=0;x<S;x++){bool f=free&bit(V[y][x]);if(f)b[y][x/64]|=bit(x%64);P[y+1][x+1]=P[y][x+1]+P[y+1][x]-P[y][x]+!f;}
 for(auto &r:D)fill(r,r+S+1,0);
 for(int n:ids){int count=0;for(int r=0;r<2;r++){int w=n+r,h=n+1-r;for(int y=0;y+h<=S;y++)for(int x=0;x+w<=S;x++)if(P[y+h][x+w]-P[y+h][x]-P[y][x+w]+P[y][x]==0){count++;D[y][x]++;D[y+h][x]--;D[y][x+w]--;D[y+h][x+w]++;}}if(!count){nofit++;return;}}
 for(int y=0;y<S;y++)for(int x=0;x<S;x++){if(y)D[y][x]+=D[y-1][x];if(x)D[y][x]+=D[y][x-1];if(x&&y)D[y][x]-=D[y-1][x-1];if((free&bit(V[y][x]))&&!D[y][x]){uncovered++;return;}}
 exact++;uint64_t before=nodes;ans.clear();bool ok=dfs(b,ids,1023);cout<<"exact";for(int i=0;i<K;i++)if(R&bit(i))cout<<' '<<T[i].n;cout<<" nodes "<<nodes-before<<" result "<<ok<<endl;if(ok){success++;for(auto t:ans)cout<<"tile "<<t.n<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<endl;}
}
void enumerate(int i,int k,uint64_t R){if(!k){check(R);return;}for(int j=i;j<=K-k;j++)enumerate(j+1,k-1,R|bit(j));}
int main(){init();enumerate(0,6,0);assert(all==376740);assert(area==nofit+uncovered+exact);cout<<"all="<<all<<" hit="<<hit<<" area="<<area<<" nofit="<<nofit<<" uncovered="<<uncovered<<" exact="<<exact<<" nodes="<<nodes<<" success="<<success<<endl;}
