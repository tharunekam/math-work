// Exact fixed-orientation bounded integer-coordinate repair via disjunctive precedence.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
constexpr int S=198,NMAX=52;
struct Tile{int n,x,y,w,h;};vector<Tile>T;int N,side;long long nodes,budget;bool exhausted;
struct Edge{int a,b,d;}; // start[a] + size[a] <= start[b] on axis d
struct State{int lo[2][NMAX],hi[2][NMAX];vector<Edge> edges;};
int len(int i,int d){return d?T[i].h:T[i].w;}
bool prop(State&s){ // finite monotone tightening, positive cycle must eventually contradict bounded domains
 bool ch=true;while(ch){ch=false;for(auto e:s.edges){int d=e.d,a=e.a,b=e.b,w=len(a,d);int l=s.lo[d][a]+w,h=s.hi[d][b]-w;if(l>s.lo[d][b]){s.lo[d][b]=l;ch=true;}if(h<s.hi[d][a]){s.hi[d][a]=h;ch=true;}if(s.lo[d][b]>s.hi[d][b]||s.lo[d][a]>s.hi[d][a])return false;}}return true;
}
bool guarantee(State const&s,Edge e){return s.hi[e.d][e.a]+len(e.a,e.d)<=s.lo[e.d][e.b];}
bool possible(State const&s,Edge e){return s.lo[e.d][e.a]+len(e.a,e.d)<=s.hi[e.d][e.b];}
// Already selected edges need not be rebranched even when their domain ranges overlap.
bool selected(State const&s,Edge e){for(auto z:s.edges)if(z.a==e.a&&z.b==e.b&&z.d==e.d)return true;return false;}
bool dfs(State s,State&out){if(nodes>=budget){exhausted=true;return false;}nodes++;if(!prop(s))return false;while(true){vector<Edge> best;int bestscore=-1;bool force=false;for(int i=0;i<N&&!force;i++)for(int j=i+1;j<N;j++){Edge opts[4]={{i,j,0},{j,i,0},{i,j,1},{j,i,1}};bool done=false;for(auto e:opts)if(guarantee(s,e)||selected(s,e)){done=true;break;}if(done)continue;vector<Edge> can;for(auto e:opts)if(possible(s,e))can.push_back(e);if(can.empty())return false;if(can.size()==1){s.edges.push_back(can[0]);if(!prop(s))return false;force=true;break;}int score=0;for(auto e:can)score+=s.hi[e.d][e.b]-s.lo[e.d][e.a]-len(e.a,e.d);if(best.empty()||can.size()<best.size()||(can.size()==best.size()&&score<bestscore)){best=can;bestscore=score;}}
 if(force)continue;if(best.empty()){out=s;return true;}
 sort(best.begin(),best.end(),[&](Edge a,Edge b){auto value=[&](Edge e){int x=e.d?T[e.a].y:T[e.a].x,y=e.d?T[e.b].y:T[e.b].x;return y-x-len(e.a,e.d);};return value(a)>value(b);});
 for(auto e:best){State c=s;c.edges.push_back(e);if(dfs(c,out))return true;if(exhausted)return false;}return false;}}
int main(int argc,char**argv){assert(argc==5);ifstream in(argv[1]);Tile t;while(in>>t.n>>t.x>>t.y>>t.w>>t.h)T.push_back(t);N=T.size();side=stoi(argv[2]);int R=stoi(argv[3]);budget=stoll(argv[4]);assert(N>0&&N<=NMAX&&side>0);State s{};int area=0;for(int i=0;i<N;i++){auto t=T[i];area+=t.w*t.h;for(int d=0;d<2;d++){int v=d?t.y:t.x;s.lo[d][i]=max(0,v-R);s.hi[d][i]=min(side-len(i,d),v+R);assert(s.lo[d][i]<=s.hi[d][i]);}}assert(area==side*side);State out;bool yes=dfs(s,out);cout<<"radius="<<R<<" nodes="<<nodes<<" status="<<(yes?"SAT":exhausted?"UNKNOWN":"UNSAT")<<'\n';if(yes){vector<int>g(side*side);for(int i=0;i<N;i++){int x=out.lo[0][i],y=out.lo[1][i];auto t=T[i];assert(abs(x-t.x)<=R&&abs(y-t.y)<=R);cout<<t.n<<' '<<x<<' '<<y<<' '<<t.w<<' '<<t.h<<'\n';for(int v=y;v<y+t.h;v++)for(int u=x;u<x+t.w;u++){assert(v>=0&&u>=0&&v<side&&u<side);g[v*side+u]++;}}for(int c:g)assert(c==1);} }
