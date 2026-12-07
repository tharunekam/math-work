#define main original_main
#include "radius11-ac.cpp"
#undef main
#include <cmath>
#include <chrono>
#include <fstream>
using P=array<Tile,L>;
int intersection(const Tile&a,const Tile&b){return max(0,min(a.x+a.w,b.x+b.w)-max(a.x,b.x))*max(0,min(a.y+a.h,b.y+b.h)-max(a.y,b.y));}
int cost(const P&a,int i,const Tile&t){int s=0;for(int j=0;j<L;j++)if(j!=i)s+=intersection(a[j],t);return s;}
int energy(const P&a){int s=0;for(int i=0;i<L;i++)for(int j=0;j<i;j++)s+=intersection(a[i],a[j]);return s;}
int main(int argc,char**argv){assert(argc==3||argc==5);int seed=stoi(argv[1]),steps=stoi(argv[2]);mt19937 rng(seed);P a,best;for(int i=0;i<K;i++)a[i]=T[i];for(int i=K;i<L;i++){int n=label(i);a[i]={n,int(rng()%(S-n)),int(rng()%(S-n)),n,n+1};}double peak=85.0; if(argc==5){ifstream in(argv[3]);for(int i=0;i<L;i++){Tile q;assert(in>>q.n>>q.x>>q.y>>q.w>>q.h);assert(q.n==label(i));a[i]=q;}peak=stod(argv[4]);}int val=energy(a),bv=val;best=a;auto save=[&](int iter){assert(energy(a)==val);int grid[S][S]={};int sum=0,covered=0,excess=0;U ids=0;for(auto p:a){assert(p.x>=0&&p.y>=0&&p.x+p.w<=S&&p.y+p.h<=S&&min(p.w,p.h)==p.n&&max(p.w,p.h)==p.n+1);assert(!(ids&bit(p.n)));ids|=bit(p.n);sum+=p.w*p.h;for(int y=p.y;y<p.y+p.h;y++)for(int x=p.x;x<p.x+p.w;x++)grid[y][x]++;}assert(sum==S*S);int cross=0;for(auto &row:grid)for(int c:row){covered+=c>0;excess+=max(0,c-1);cross+=c*(c-1)/2;}assert(cross==val&&excess==S*S-covered);cout<<"seed="<<seed<<" iter="<<iter<<" energy="<<val<<" covered="<<covered<<" holes="<<S*S-covered<<"\n";for(auto p:a)cout<<p.n<<' '<<p.x<<' '<<p.y<<' '<<p.w<<' '<<p.h<<'\n';cout<<"END\n"<<flush;};save(0);
 for(int it=1;it<=steps&&bv;it++){// Reheat periodically; energy is exact integer overlap, zero iff complete.
   int phase=(it-1)%200000;double temp=2.0+peak*pow(1.0-phase/200000.0,3);if(phase==0&&it>1){a=best;val=bv;}
   int i=rng()%L; if(rng()%4!=0){for(int tryi=0;tryi<8&&cost(a,i,a[i])==0;tryi++)i=rng()%L;}
   Tile t=a[i];int old=cost(a,i,t);int kind=rng()%100;
   if(kind<5){int j=rng()%L;if(i==j)continue;Tile u=a[j];swap(t.x,u.x);swap(t.y,u.y);if(rng()%2)swap(t.w,t.h);if(rng()%2)swap(u.w,u.h);t.x=clamp(t.x,0,S-t.w);t.y=clamp(t.y,0,S-t.h);u.x=clamp(u.x,0,S-u.w);u.y=clamp(u.y,0,S-u.h);int oldPair=old+cost(a,j,a[j])-intersection(a[i],a[j]);Tile oldI=a[i],oldJ=a[j];a[i]=t;a[j]=u;int delta=cost(a,i,t)+cost(a,j,u)-intersection(t,u)-oldPair;if(delta<=0||generate_canonical<double,32>(rng)<exp(-delta/temp)){val+=delta;if(val<bv){bv=val;best=a;save(it);}}else{a[i]=oldI;a[j]=oldJ;}continue;}

   if(kind<10){swap(t.w,t.h);t.x=clamp(t.x,0,S-t.w);t.y=clamp(t.y,0,S-t.h);}else if(kind<25){t.x=rng()%(S-t.w+1);t.y=rng()%(S-t.h+1);}else if(kind<50){int j=rng()%L;switch(rng()%4){case 0:t.x=a[j].x+a[j].w;break;case 1:t.x=a[j].x-t.w;break;case 2:t.y=a[j].y+a[j].h;break;case 3:t.y=a[j].y-t.h;break;}t.x=clamp(t.x,0,S-t.w);t.y=clamp(t.y,0,S-t.h);}else{int d=(rng()%5==0)?12:3;int delta=int(rng()%(2*d+1))-d;if(rng()%2)t.x=clamp(t.x+delta,0,S-t.w);else t.y=clamp(t.y+delta,0,S-t.h);}
   int diff=cost(a,i,t)-old;if(diff<=0||generate_canonical<double,32>(rng)<exp(-diff/temp)){a[i]=t;val+=diff;if(val<bv){bv=val;best=a;save(it);}}
 }
 cout<<"FINAL best="<<bv<<" steps="<<steps<<"\n";return 0;
}
