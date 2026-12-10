// Exact partial-graph diagnostic for the forced strip in strip.md.
// No external libraries. A numerical search does not certify a Lean result.
#include <array>
#include <algorithm>
#include <cstdlib>
#include <cstdint>
#include <cstdio>
#include <chrono>
using W=uint64_t;
constexpr W one(int v){return W(1)<<(v%35);}
constexpr int opp(int v){return v<35?35:0;}
constexpr W all=(W(1)<<35)-1;
int pop(W w){return __builtin_popcountll(w);}
int next(W &w){int k=__builtin_ctzll(w);w&=w-1;return k;}
struct G{
 W n[70]{}; int used[2]{};
 int fresh(int color){return 35*color+used[color]++;}
 void add(int x,int y){n[x]|=one(y);n[y]|=one(x);}
 W hop(W s,int off)const{
  W t=0;
  while(s)t|=n[off+next(s)];
  return t;
 }
 W within(int x,int k)const{
  W r=one(x);int off=x<35?0:35;
  for(int i=0;i<k;++i){r=hop(r,off);off=35-off;}
  return r;
 }
};
using Path=std::array<int,5>;
Path rung[1000];
long long calls[1000]{},closures[1000]{},prune[1000]{},steps=0,visits=0;
int depth=12,mode=0,peak=0;
long long limit=1000000;
bool stopped=false;
auto startTime=std::chrono::steady_clock::now();
double secs(){return std::chrono::duration<double>(std::chrono::steady_clock::now()-startTime).count();}
bool viable(const G& g,int d){
 W dist[70]{};
 for(int i=2;i<d;i++)for(int p:{0,4}){
  int u=rung[i][p],v=rung[i-2][4-p];
  dist[u]|=one(v);dist[v]|=one(u);
 }
 W room[2]={all,all};
 for(int t:{0,1})for(int i=0;i<g.used[t];i++){
   int x=35*t+i;if(pop(g.n[x])==3)room[t]^=one(x);
 }
 W near4[70]{};
 for(int t:{0,1})for(int i=0;i<g.used[t];i++){
  int x=35*t+i;
  near4[x]=g.within(x,4);
  if(near4[x]&dist[x])return false;
  if(pop(near4[x])==31)dist[x]=all^near4[x];
 }
 for(int t:{0,1})for(int i=0;i<g.used[t];i++){
  int x=35*t+i;
  W q=dist[x];while(q)dist[35*t+next(q)]|=one(x);
 }
 for(int t:{0,1})for(int i=0;i<g.used[t];i++){
  int x=35*t+i;
  if(pop(dist[x])>4)return false;
  W q=dist[x],taken=0;
  while(q){int y=35*t+next(q);if(taken&g.n[y])return false;taken|=g.n[y];}
 }
 if(mode==0)return true;
 G upper=g;
 for(int t:{0,1})for(int i=0;i<35;i++){
  int x=t*35+i;if(!(room[t]&one(x))) continue;
  W opts=room[1-t]&~g.within(x,7);
  if(pop(opts)+pop(g.n[x])<3)return false;
  upper.n[x]|=opts;
 }
 for(int t:{0,1})for(int i=0;i<35;i++){
  int x=t*35+i;
  if(pop(upper.within(x,4)&~dist[x])<31)return false;
 }
 return true;
}
void advance(const G& g,int d);
// Add the next rung as two forced rails then the two endpoints, then the middle.
long long attempts[1000]{};
void extend(const G& g,int d,int stage){
 if(stopped)return;
 if(++steps%65536==0 && secs()>18){stopped=true;return;}
 int pos[5]={0,4,1,3,2}; int q=pos[stage];
 int x=stage<2?rung[d-1][q]:rung[d][q==1?0:q==3?4:1];
 int o=opp(x);
 W forbid=0;
 if(stage<2) forbid=one(rung[d-1][q==0?1:3])|one(rung[d-2][q]);
 else if(stage==2)forbid=one(rung[d-1][0]);
 else if(stage==3)forbid=one(rung[d-1][4])|one(rung[d][1]);
 else forbid=one(rung[d][0])|one(rung[d][4]);
 if(stage==1)forbid|=one(rung[d][0]);
 W opts=g.n[x]&~forbid;
 if(pop(g.n[x])<3){
  W existing=(W(1)<<g.used[o/35])-1;
  W more=existing&~g.within(x,7)&~forbid;
  while(more){int y=next(more)+o;if(pop(g.n[y])<3)opts|=one(y);}
  if(g.used[o/35]<35)opts|=W(1)<<g.used[o/35];
 }
 while(opts&&!stopped){
  int v=next(opts)+o;
  G b=g;
  if(v==o+b.used[o/35])b.fresh(o/35);
  b.add(x,v);
  rung[d][q]=v;
  if(stage<2){
   if(b.within(v,4)&one(rung[d-2][4-q]))continue;
  }
  if(stage<4){extend(b,d,stage+1);continue;}
  int y=rung[d][3];
  if(!(b.n[y]&one(v))){
   if(pop(b.n[y])==3||pop(b.n[v])==3||(b.within(v,7)&one(y)))continue;
   b.add(v,y);
  }
  attempts[d+1]++;
  if(!viable(b,d+1)){prune[d+1]++;continue;}
  advance(b,d+1);
 }
}
void advance(const G& g,int d){
 calls[d]++;visits++;peak=std::max(peak,d);
 if(visits>=limit){stopped=true;return;}
 for(int i=0;i+1<d;i++){
  if((rung[i][0]==rung[d-1][0] && rung[i][4]==rung[d-1][4])||
     (rung[i][0]==rung[d-1][4] && rung[i][4]==rung[d-1][0])){
    closures[d]++;return;
  }
 }
 if(d>=depth)return;
 extend(g,d,0);
}
int main(int argc,char**argv){
 if(argc>=2)depth=std::atoi(argv[1]);
 if(argc>=3)mode=std::atoi(argv[2]);
 if(argc>=4)limit=std::atoll(argv[3]);
 if(depth<6||depth>900)return 2;
 G g;
 for(int i=0;i<6;i++)for(int j=0;j<5;j++){
    int x=g.fresh((i+j)%2);rung[i][j]=x;
    if(j>0)g.add(x,rung[i][j-1]);
    if(i>0 && (j==0||j==4))g.add(x,rung[i-1][j]);
 }
 if(!viable(g,6))return 3;
 advance(g,6);
 for(int i=6;i<=peak+1;i++)std::printf("%d %lld %lld %lld %lld\n",i,attempts[i],prune[i],calls[i],closures[i]);
 std::printf("%s %lld visits %lld steps %.6f seconds\n",stopped?"stopped":"complete",visits,steps,secs());
}
