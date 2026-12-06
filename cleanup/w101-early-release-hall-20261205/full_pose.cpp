// Exact all-coordinate and both-orientation cost minimization, with heuristic restarts.
#include <bits/stdc++.h>
using namespace std;
constexpr int S=198;
struct T{int n,x,y,w,h;};using P=vector<T>;
int ol(int x,int w,int y,int h){return max(0,min(x+w,y+h)-max(x,y));}
int cross(T a,T b){return ol(a.x,a.w,b.x,b.w)*ol(a.y,a.h,b.y,b.h);}
int cost(P const&a,int i,T t){int c=0;for(int j=0;j<(int)a.size();j++)if(j!=i)c+=cross(t,a[j]);return c;}
int energy(P const&a){int c=0;for(int i=0;i<(int)a.size();i++)for(int j=0;j<i;j++)c+=cross(a[i],a[j]);return c;}
struct Profile{int a[S+2][S+2];void build(P const&p,int skip){memset(a,0,sizeof a);for(int j=0;j<(int)p.size();j++)if(j!=skip){auto t=p[j];a[t.y+1][t.x+1]++;a[t.y+1][t.x+t.w+1]--;a[t.y+t.h+1][t.x+1]--;a[t.y+t.h+1][t.x+t.w+1]++;}for(int y=1;y<=S;y++){int d=0;for(int x=1;x<=S;x++){d+=a[y][x];a[y][x]=d+a[y-1][x];}}for(int y=1;y<=S;y++){int d=0;for(int x=1;x<=S;x++){d+=a[y][x];a[y][x]=d+a[y-1][x];}}}
int at(T t)const{return a[t.y+t.h][t.x+t.w]-a[t.y][t.x+t.w]-a[t.y+t.h][t.x]+a[t.y][t.x];}};
void save(P const&p,int seed,int step){int g[S][S]={},area=0;set<int> labs;for(auto t:p){assert(labs.insert(t.n).second&&min(t.w,t.h)==t.n&&max(t.w,t.h)==t.n+1&&t.x>=0&&t.y>=0&&t.x+t.w<=S&&t.y+t.h<=S);area+=t.w*t.h;for(int y=t.y;y<t.y+t.h;y++)for(int x=t.x;x<t.x+t.w;x++)g[y][x]++;}assert(area==S*S);int holes=0,pairs=0,extra=0;for(auto&r:g)for(int v:r){holes+=v==0;pairs+=v*(v-1)/2;extra+=max(0,v-1);}assert(holes==extra&&pairs==energy(p));cout<<"seed="<<seed<<" step="<<step<<" energy="<<pairs<<" holes="<<holes<<'\n';for(auto t:p)cout<<t.n<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<'\n';cout<<"END\n"<<flush;}
int main(int argc,char**argv){assert(argc==6);int seed=stoi(argv[1]),steps=stoi(argv[2]),period=stoi(argv[4]);double peak=stod(argv[5]);mt19937 rng(seed);ifstream f(argv[3]);P p;T t;while(f>>t.n>>t.x>>t.y>>t.w>>t.h)p.push_back(t);assert(p.size()==32);Profile prof;int N=p.size(),val=energy(p),bv=val;P best=p;save(p,seed,0);for(int i=0;i<N;i++){prof.build(p,i);for(int k=0;k<100;k++){T z=p[i];if(rng()%2)swap(z.w,z.h);z.x=rng()%(S-z.w+1);z.y=rng()%(S-z.h+1);assert(prof.at(z)==cost(p,i,z));}}cerr<<"profile_controls=3200 all_match\n";
for(int it=1;it<=steps&&bv;it++){int phase=(it-1)%period;if(!phase&&it>1){p=best;val=bv;}double temp=.15+peak*pow(1.-double(phase)/period,3);int i=rng()%N; if(rng()%4!=0)for(int k=0;k<7&&cost(p,i,p[i])==0;k++)i=rng()%N;int old=cost(p,i,p[i]);prof.build(p,i);T z=p[i],chosen=z;int minc=INT_MAX,ties=0; // geometric threshold; sample uniformly among positions in the selected sublevel
for(int rot=0;rot<2;rot++){z.w=z.n+rot;z.h=z.n+1-rot;for(z.y=0;z.y<=S-z.h;z.y++)for(z.x=0;z.x<=S-z.w;z.x++){int c=prof.at(z);if(c<minc){minc=c;ties=0;}if(c==minc&&rng()%++ties==0)chosen=z;}}
int allowance=int(-temp*log(max(1e-12,generate_canonical<double,32>(rng))));if(allowance>0){int k=0;for(int rot=0;rot<2;rot++){z.w=z.n+rot;z.h=z.n+1-rot;for(z.y=0;z.y<=S-z.h;z.y++)for(z.x=0;z.x<=S-z.w;z.x++)if(prof.at(z)<=minc+allowance&&rng()%++k==0)chosen=z;}}int nc=prof.at(chosen);assert(nc==cost(p,i,chosen));p[i]=chosen;val+=nc-old;if(val<bv){assert(val==energy(p));best=p;bv=val;save(p,seed,it);}if(it%1000==0)assert(val==energy(p));}
cout<<"FINAL seed="<<seed<<" energy="<<bv<<" requested_steps="<<steps<<'\n';}
