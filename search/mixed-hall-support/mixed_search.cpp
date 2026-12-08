// Independent binary search for a strict mixed-Hall obstruction.
// W878 normalized labels, following Oceanswave's tree normalization.
#include <bits/stdc++.h>
using namespace std; using W=uint64_t;
constexpr W ALL=(1ULL<<35)-1,L=255,H=65280,E=15ULL<<31,A=L|H|E;
int pc(W x){return __builtin_popcountll(x);} int lo(W x){return __builtin_ctzll(x);} W bit(int x){return 1ULL<<x;}
using Rows=array<W,35>; using Graph=array<Rows,2>;
Graph g{},f{}; vector<array<int,3>> path; long long nodes=0,limit=200000; int mask;
void edge(int p,int l,bool yes,bool add){auto &r=yes?g:f;if(add){r[0][p]|=bit(l);r[1][l]|=bit(p);}else{r[0][p]&=~bit(l);r[1][l]&=~bit(p);}}
W uni(W b,const Rows&r){W z=0;while(b){int i=lo(b);b&=b-1;z|=r[i];}return z;}
W odd(int p){W z=0,x=bit(p);for(int i=0;i<4;i++){z|=uni(x,g[0]);x|=uni(z,g[1]);}return z;}
struct Group {W domain;int demand,label;};
bool hall(const vector<Group>&a,int &bad){W u[64]={};int d[64]={};for(int s=1;s<(1<<a.size());s++){int i=lo(s),t=s&(s-1);u[s]=u[t]|a[i].domain;d[s]=d[t]+a[i].demand;if(pc(u[s])<d[s]){bad=s;return false;}}return true;}
void init(){g={};f={};edge(20,26,1,1);for(int i=0;i<2;i++){edge(20,24+i,1,1);edge(21+i,26,1,1);}for(int i=0;i<4;i++){edge(16+i,24+i/2,1,1);edge(21+i/2,27+i,1,1);}for(int i=0;i<8;i++){edge(16+i/2,16+i,1,1);edge(23+i,27+i/2,1,1);}for(int i=0;i<16;i++){edge(i,16+i/2,1,1);edge(23+i/2,i,1,1);}for(int i=0;i<4;i++)for(int j=0;j<4;j++)edge(31+i,31+j,(mask>>(4*i+j))&1,1);}
bool dfs(){if(++nodes>limit)return false; Graph cand{},u=g;W room[2]={};for(int s=0;s<2;s++)for(int v=0;v<35;v++)if((A&bit(v))&&pc(g[s][v])<3)room[s]|=bit(v);
for(W b=room[0];b;b&=b-1){int p=lo(b);cand[0][p]=room[1]&~(odd(p)|f[0][p]);for(W z=cand[0][p];z;z&=z-1){int l=lo(z);cand[1][l]|=bit(p);u[0][p]|=bit(l);u[1][l]|=bit(p);}}
int bp=-1,bl=-1;tuple<int,int,int,int> best={9,9,9,99};for(int s=0;s<2;s++)for(W b=room[s];b;b&=b-1){int v=lo(b),d=3-pc(g[s][v]);W c=cand[s][v];int slots=!!(c&L)+!!(c&H)+min(3,pc(c&E));if(slots<d)return false;W pick=c;if(slots==d){for(W h:{L,H})if((c&h)&&pc(c&h)<pc(pick))pick=c&h;if(c&E)pick=bit(lo(c&E));}auto t=make_tuple(v<31,pc(pick),v<31,v);if(pick&&t<best){best=t;bp=s?lo(pick):v;bl=s?v:lo(pick);}}
Graph two{};for(int s=0;s<2;s++)for(int v=0;v<35;v++)two[s][v]=bit(v)|uni(u[s][v],u[1-s]);
// First enforce all original partial-Hall constraints, not only full layers.
for(int s=0;s<2;s++)for(int v=0;v<35;v++){W K=uni(g[s][v],g[1-s])&~bit(v),ex=ALL&~(K|bit(v));if(pc(uni(two[s][v],two[s]))<31)return false;vector<Group>a;for(W b=K;b;b&=b-1){int y=lo(b);a.push_back({two[s][y]&ex,4,y});}int bad;if(!hall(a,bad))return false;}
for(int s=0;s<2;s++)for(int v=0;v<35;v++){W lines=g[s][v],K=uni(lines,g[1-s])&~bit(v),ex=ALL&~(K|bit(v));vector<Group>a;for(W b=K;b;b&=b-1){int y=lo(b);a.push_back({two[s][y]&ex,4,y});}for(W b=lines;b;b&=b-1){int l=lo(b),missing=3-pc(g[1-s][l]);if(missing)a.push_back({uni(u[1-s][l]&ex,two[s])&ex,5*missing,35+l});}int missing=3-pc(lines);if(missing)a.push_back({uni(uni(u[s][v]&~lines,u[1-s])&ex,two[s])&ex,10*missing,70});int bad;if(!hall(a,bad)){cout<<"mask "<<mask<<" nodes "<<nodes<<" depth "<<path.size()<<" side "<<s<<" center "<<v<<" K "<<K<<" subset "<<bad<<"\n";for(auto x:path)cout<<x[0]<<","<<x[1]<<","<<x[2]<<";";cout<<"\n";for(auto x:a)cout<<x.label<<","<<x.demand<<","<<x.domain<<";";cout<<"\n";return true;}}
if(bp<0)return false;for(bool yes:{true,false}){edge(bp,bl,yes,1);path.push_back({bp,bl,yes});if(dfs())return true;path.pop_back();edge(bp,bl,yes,0);if(nodes>limit)return false;}return false;}
int main(int argc,char**argv){mask=argc>1?atoi(argv[1]):4397;if(argc>2)limit=atoll(argv[2]);init();if(!dfs()){cerr<<"no witness in "<<nodes<<" nodes\n";return 1;}}
