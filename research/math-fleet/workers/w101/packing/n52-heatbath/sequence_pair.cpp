// Sequence-pair search for fixed 198x198 original-oblong inventories.
// A common order in the two permutations means horizontal precedence;
// opposite orders mean vertical precedence. Longest paths give exact starts.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <vector>
using namespace std;
constexpr int S=198, MAX=52;
struct Tile{int n,x,y,w,h;};
struct State{array<int,MAX> p,q,r;};
struct Eval{int W,H,over,excess;array<Tile,MAX> t;};
int N; array<int,MAX> labels;
Eval evaluate(const State &s){
 Eval e{};array<int,MAX> pos{},x{},y{};for(int i=0;i<N;i++)pos[s.q[i]]=i;
 for(int j=0;j<N;j++){int b=s.p[j],w=labels[b]+s.r[b],h=labels[b]+1-s.r[b];e.t[b]={labels[b],x[b],y[b],w,h};e.W=max(e.W,x[b]+w);e.H=max(e.H,y[b]+h);
 for(int k=j+1;k<N;k++){int a=s.p[k];if(pos[b]<pos[a])x[a]=max(x[a],x[b]+w);else y[a]=max(y[a],y[b]+h);}}
 for(int i=0;i<N;i++){auto t=e.t[i];e.excess+=max(0,t.x+t.w-S)*t.h+max(0,t.y+t.h-S)*t.w;}
 e.over=max(0,e.W-S)+max(0,e.H-S);return e;
}
int energy(const Eval &e){return 40*e.over+e.excess/8+abs(e.W-S)+abs(e.H-S);}
int clamp_check(Eval e, bool print){int g[S][S]={};int area=0,holes=0,excess=0,pairs=0;for(int i=0;i<N;i++){auto &t=e.t[i];t.x=clamp(t.x,0,S-t.w);t.y=clamp(t.y,0,S-t.h);assert(min(t.w,t.h)==t.n&&max(t.w,t.h)==t.n+1);area+=t.w*t.h;for(int y=t.y;y<t.y+t.h;y++)for(int x=t.x;x<t.x+t.w;x++)g[y][x]++;}assert(area==S*S);for(auto &r:g)for(int c:r){holes+=c==0;excess+=max(0,c-1);pairs+=c*(c-1)/2;}assert(holes==excess);if(print){cout<<"box="<<e.W<<'x'<<e.H<<" holes="<<holes<<" pairs="<<pairs<<'\n';for(int i=0;i<N;i++){auto t=e.t[i];cout<<t.n<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<'\n';}cout<<"END\n"<<flush;}return holes;}
State start(const vector<Tile>&seed,mt19937 &rng,int noise){State s{};array<int,MAX> a{},b{};for(int i=0;i<N;i++){s.p[i]=s.q[i]=i;auto t=seed[i];s.r[i]=t.w-t.n;int cx=2*t.x+t.w,cy=2*t.y+t.h; a[i]=cx+cy+(noise?int(rng()%(2*noise+1))-noise:0);b[i]=cx-cy+(noise?int(rng()%(2*noise+1))-noise:0);}sort(s.p.begin(),s.p.begin()+N,[&](int i,int j){return pair{a[i],i}<pair{a[j],j};});sort(s.q.begin(),s.q.begin()+N,[&](int i,int j){return pair{b[i],i}<pair{b[j],j};});return s;}
int main(int argc,char**argv){assert(argc==5);int seed=stoi(argv[1]),steps=stoi(argv[2]),noise=stoi(argv[4]);mt19937 rng(seed);vector<Tile> input;ifstream in(argv[3]);Tile t;while(in>>t.n>>t.x>>t.y>>t.w>>t.h)input.push_back(t);N=input.size();assert(N>0&&N<=MAX);int sum=0;for(int i=0;i<N;i++){labels[i]=input[i].n;sum+=labels[i]*(labels[i]+1);}assert(sum==S*S);State s=start(input,rng,noise),best=s;Eval e=evaluate(s);int en=energy(e),be=en,bholes=clamp_check(e,true);cout<<"start seed="<<seed<<" energy="<<en<<'\n';int period=25000;
 for(int it=1;it<=steps;it++){int phase=(it-1)%period;if(!phase&&it>1){s=best;e=evaluate(s);en=energy(e);}double temp=1+90*pow(1.0-double(phase)/period,2);State ns=s;int a=rng()%N,b=rng()%N,kind=rng()%100;if(kind<22){ns.r[a]^=1;}else if(kind<58){auto &v=(rng()%2)?ns.p:ns.q;if(rng()%2)b=clamp(a+((rng()%2)?1:-1),0,N-1);swap(v[a],v[b]);}else if(kind<78){auto &v=(rng()%2)?ns.p:ns.q;if(a<b)rotate(v.begin()+a,v.begin()+a+1,v.begin()+b+1);else if(b<a)rotate(v.begin()+b,v.begin()+a,v.begin()+a+1);}else{int u=ns.p[a],v=ns.p[b];swap(ns.p[a],ns.p[b]);for(int j=0;j<N;j++){if(ns.q[j]==u)ns.q[j]=v;else if(ns.q[j]==v)ns.q[j]=u;}if(kind>=95)swap(ns.r[u],ns.r[v]);}
 Eval ne=evaluate(ns);int nn=energy(ne);if(nn<=en||generate_canonical<double,32>(rng)<exp(double(en-nn)/temp)){s=ns;e=ne;en=nn;if(en<be){be=en;best=s;cout<<"iter="<<it<<" energy="<<be<<" box="<<e.W<<'x'<<e.H<<'\n';}if(e.over<=12&&(en==be||it%1000==0)){int h=clamp_check(e,false);if(h<bholes){bholes=h;cout<<"improved seed="<<seed<<" iter="<<it<<' ';clamp_check(e,true);}if(h==0){assert(e.over==0);break;}}}}
 cout<<"FINAL seed="<<seed<<" energy="<<be<<" holes="<<bholes<<" steps="<<steps<<'\n';}
