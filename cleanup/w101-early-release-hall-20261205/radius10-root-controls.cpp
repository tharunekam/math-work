#define main radius_main
#include "radius10-root-corner.cpp"
#undef main
#include <random>
#include <set>
struct C {int x,y;vector<Tile> options;};
bool intersects(const Tile&a,const Tile&b){return !(a.x+a.w<=b.x||b.x+b.w<=a.x||a.y+a.h<=b.y||b.y+b.h<=a.y);}
bool contains(const Tile&a,const C&b){return a.x<=b.x&&b.x<a.x+a.w&&a.y<=b.y&&b.y<a.y+a.h;}
bool ref_dfs(const vector<C>&cs,vector<Tile>&placed){
 vector<Tile> best; bool found=false;
 for(auto &c:cs){bool done=false;for(auto p:placed)if(contains(p,c)){done=true;break;}if(done)continue;
  vector<Tile> opts;for(auto p:c.options){bool ok=true;for(auto q:placed)if(p.n==q.n||intersects(p,q)){ok=false;break;}if(ok)opts.push_back(p);}
  if(opts.empty())return false;
  if(!found||opts.size()<best.size()){found=true;best=move(opts);}
 }
 if(!found)return true;
 for(auto p:best){placed.push_back(p);if(ref_dfs(cs,placed))return true;placed.pop_back();}
 return false;
}
bool ref_root(uint32_t R){
 bool grid[S][S];for(auto &row:grid)fill(row,row+S,true);
 for(int i=0;i<K;i++)if(!(R&bit(i))){auto p=T[i];for(int y=p.y;y<p.y+p.h;y++)for(int x=p.x;x<p.x+p.w;x++)grid[y][x]=false;}
 auto free=[&](int x,int y){return x>=0&&x<S&&y>=0&&y<S&&grid[y][x];};
 vector<int> ids(M,M+4);for(int i=0;i<K;i++)if(R&bit(i))ids.push_back(T[i].n);
 vector<C> cs;
 for(int y=0;y<S;y++)for(int x=0;x<S;x++)if(free(x,y))for(int dx:{-1,1})for(int dy:{-1,1})if(!free(x+dx,y)&&!free(x,y+dy)){
  C c{x,y,{}};
  for(int n:ids)for(int rot=0;rot<2;rot++){int w=n+rot,h=n+1-rot,xx=dx==1?x-w+1:x,yy=dy==1?y-h+1:y;
   if(xx<0||yy<0||xx+w>S||yy+h>S)continue;bool ok=true;
   for(int b=yy;b<yy+h&&ok;b++)for(int a=xx;a<xx+w;a++)if(!grid[b][a]){ok=false;break;}
   if(ok)c.options.push_back({n,xx,yy,w,h});
  }if(c.options.empty())return false;cs.push_back(move(c));
 }
 vector<Tile> placed;return ref_dfs(cs,placed);
}
int main(){init();mt19937 rng(728102);int yes=0,no=0;
 auto test=[&](uint32_t R){bool a=root_ok(R),b=ref_root(R);assert(a==b);if(a)yes++;else no++;};
 for(int r=6;r<=10;r++)for(int t=0;t<40;t++){array<int,K> seq;for(int i=0;i<K;i++)seq[i]=i;shuffle(seq.begin(),seq.end(),rng);uint32_t R=0;for(int i=0;i<r;i++)R|=bit(seq[i]);test(R);}
 for(uint32_t R:{34880112u,35002992u,51423856u,58763888u,51546736u,35066480u,58778224u,58827376u,51561072u,51610224u,52068976u,58779760u})test(R);
 cout<<"independent joint corner controls "<<yes+no<<" positive "<<yes<<" negative "<<no<<" mismatches 0\n";
}
