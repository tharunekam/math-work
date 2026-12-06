// Exact one-coordinate cost profiles, Gibbs proposals and compound exchanges.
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
constexpr int S=198;
struct Tile{int n,x,y,w,h;}; using P=vector<Tile>;
int ov(int x,int w,int y,int h){return max(0,min(x+w,y+h)-max(x,y));}
int cross(Tile a,Tile b){return ov(a.x,a.w,b.x,b.w)*ov(a.y,a.h,b.y,b.h);}
int cost(P const&a,int i,Tile t){int r=0;for(int j=0;j<(int)a.size();j++)if(j!=i)r+=cross(a[j],t);return r;}
int energy(P const&a){int r=0;for(int i=0;i<(int)a.size();i++)for(int j=0;j<i;j++)r+=cross(a[i],a[j]);return r;}
// Discrete second difference of overlap length is +1,-1,-1,+1 at the four breakpoints.
// Accumulate weighted hinge functions over all other rectangles, then prefix twice.
vector<int> profile(P const&a,int i,Tile t,bool axis){int w=axis?t.h:t.w,limit=S-w;vector<int>d(S*3+3);int off=S;for(int j=0;j<(int)a.size();j++)if(j!=i){auto z=a[j];int p=axis?z.y:z.x,b=axis?z.h:z.w;int c=axis?ov(t.x,t.w,z.x,z.w):ov(t.y,t.h,z.y,z.h);if(!c)continue;d[off+p-w]+=c;d[off+p-w+b]-=c;d[off+p]-=c;d[off+p+b]+=c;}vector<int>r(limit+1);int slope=0,val=0;for(int x=-S;x<=limit;x++){val+=slope;slope+=d[off+x];if(x>=0)r[x]=val;}return r;}
int sample(vector<int> const&r,double temp,mt19937&rng){int m=*min_element(r.begin(),r.end());vector<double>c(r.size());double sum=0;for(int i=0;i<(int)r.size();i++){sum+=exp(-(r[i]-m)/temp);c[i]=sum;}return lower_bound(c.begin(),c.end(),generate_canonical<double,32>(rng)*sum)-c.begin();}
int save(P const&a,int seed,int it){int g[S][S]={};int sum=0,pairs=0,holes=0,extra=0;for(auto t:a){assert(t.x>=0&&t.y>=0&&t.x+t.w<=S&&t.y+t.h<=S&&min(t.w,t.h)==t.n&&max(t.w,t.h)==t.n+1);sum+=t.w*t.h;for(int y=t.y;y<t.y+t.h;y++)for(int x=t.x;x<t.x+t.w;x++)g[y][x]++;}assert(sum==S*S);for(auto&r:g)for(int c:r){pairs+=c*(c-1)/2;holes+=c==0;extra+=max(0,c-1);}assert(holes==extra&&pairs==energy(a));cout<<"seed="<<seed<<" iter="<<it<<" energy="<<pairs<<" holes="<<holes<<'\n';for(auto t:a)cout<<t.n<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<'\n';cout<<"END\n"<<flush;return holes;}
int main(int argc,char**argv){assert(argc==6);int seed=stoi(argv[1]),steps=stoi(argv[2]);mt19937 rng(seed);P a;Tile t;ifstream in(argv[3]);while(in>>t.n>>t.x>>t.y>>t.w>>t.h)a.push_back(t);double peak=stod(argv[4]);int period=stoi(argv[5]),N=a.size();assert(N>0);int val=energy(a),bv=val;P best=a;save(a,seed,0);
 // Compare both exact profile implementations on 2,000 random legal one-axis positions.
 for(int k=0;k<2000;k++){int i=rng()%N;Tile t=a[i];if(rng()%2)swap(t.w,t.h);t.x=rng()%(S-t.w+1);t.y=rng()%(S-t.h+1);bool ax=rng()%2;auto p=profile(a,i,t,ax);for(int j=0;j<(int)p.size();j++){Tile z=t;if(ax)z.y=j;else z.x=j;assert(p[j]==cost(a,i,z));}}cerr<<"profile_controls=2000 all_positions_match\n";
 for(int it=1;it<=steps&&bv;it++){int phase=(it-1)%period;if(!phase&&it>1){a=best;val=bv;}double temp=.7+peak*pow(1.-double(phase)/period,3);int i=rng()%N;if(rng()%3)for(int j=0;j<6&&cost(a,i,a[i])==0;j++)i=rng()%N;int kind=rng()%100;Tile t=a[i];int old=cost(a,i,t);
 if(kind<12){int j=rng()%N;if(i==j)continue;Tile u=a[j];swap(t.x,u.x);swap(t.y,u.y);if(rng()%2)swap(t.w,t.h);if(rng()%2)swap(u.w,u.h);t.x=clamp(t.x,0,S-t.w);t.y=clamp(t.y,0,S-t.h);u.x=clamp(u.x,0,S-u.w);u.y=clamp(u.y,0,S-u.h);int before=old+cost(a,j,a[j])-cross(a[i],a[j]);Tile oi=a[i],oj=a[j];a[i]=t;a[j]=u;int diff=cost(a,i,t)+cost(a,j,u)-cross(t,u)-before;if(diff<=0||generate_canonical<double,32>(rng)<exp(-diff/temp))val+=diff;else{a[i]=oi;a[j]=oj;}}
 else if(kind<18){P c=a;bool ax=rng()%2,side=rng()%2;int cut=rng()%S,delta=int(rng()%7)-3;if(!delta)continue;bool ok=true;for(auto&p:c){int &x=ax?p.y:p.x,w=ax?p.h:p.w;if((x>=cut)!=side)continue;x+=delta;if(x<0||x+w>S){ok=false;break;}}if(!ok)continue;int e=energy(c),diff=e-val;if(diff<=0||generate_canonical<double,32>(rng)<exp(-diff/temp)){a=c;val=e;}}
 else{bool rotate=kind<28;if(rotate){swap(t.w,t.h);t.x=clamp(t.x,0,S-t.w);t.y=clamp(t.y,0,S-t.h);}bool axis=rng()%2;auto p=profile(a,i,t,axis);int z=sample(p,temp,rng);if(axis)t.y=z;else t.x=z; // Non-rotation Gibbs proposals are accepted exactly; rotation proposals use a heuristic acceptance rule.
 int diff=cost(a,i,t)-old;if(!rotate||diff<=0||generate_canonical<double,32>(rng)<exp(-diff/temp)){a[i]=t;val+=diff;}}
 if(val<bv){assert(val==energy(a));bv=val;best=a;save(a,seed,it);}if(it%100000==0)assert(val==energy(a));}
 cout<<"FINAL seed="<<seed<<" energy="<<bv<<" steps="<<steps<<'\n';}
