// Overlap-aware exact corner screening and complete residual search.
#define main old_main
#include "radius11-ac.cpp"
#undef main
#include <fstream>
#include <set>
array<Tile,L> seed;
U cell[S][S];
constexpr U wall=1ULL<<L;
struct C {U free, a, b; vector<U> req;};
vector<C> corners;
vector<pair<int,int>> edges;
vector<int> incident,isolated;
U tested=0,pass=0,found=0;
U at(int x,int y){return x<0||y<0||x>=S||y>=S?wall:cell[y][x];}
U requirement(int i,int x,int y,int w,int h){U r=bit(i);for(int j=0;j<L;j++){auto t=seed[j];if(x<t.x+t.w&&t.x<x+w&&y<t.y+t.h&&t.y<y+h)r|=bit(j);}return r;}
bool screen(U R){for(auto&c:corners)if(!(c.free&~R)&&(c.a&~R)&&(c.b&~R)){bool ok=false;for(U r:c.req)if(!(r&~R)){ok=true;break;}if(!ok)return false;}return true;}
Board residual(U R){Board b{};for(auto&row:b)row={~U(0),~U(0),~U(0),63};for(int i=0;i<L;i++)if(!(R&bit(i))){auto t=seed[i];assert(fits(b,t.x,t.y,t.w,t.h));flip(b,{i,t.x,t.y,t.w,t.h,0});}return b;}
bool dynamic_corner(Board const&b,U unused){for(int y=0;y<S;y++)for(int x=0;x<S;x++)if(b[y][x/64]&bit(x%64))for(int dx:{-1,1})for(int dy:{-1,1}){auto blocked=[&](int a,int z){return a<0||a>=S||z<0||z>=S||!(b[z][a/64]&bit(a%64));};if(!blocked(x+dx,y)||!blocked(x,y+dy))continue;bool ok=false;for(U u=unused;u;u&=u-1){int n=label(low(u));for(int rot=0;rot<2;rot++){int w=n+rot,h=n+1-rot;if(fits(b,dx==1?x-w+1:x,dy==1?y-h+1:y,w,h))ok=true;}}if(!ok)return false;}return true;}
void checknear(U R){tested++;if(!screen(R))return;pass++;auto b=residual(R);ans.clear();if(dfs(b,R)){found++;cout<<"FOUND mask="<<R<<'\n';for(int i=0;i<L;i++)if(!(R&bit(i))){auto t=seed[i];cout<<t.n<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<'\n';}for(auto t:ans)cout<<label(t.i)<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<'\n';cout<<"END\n"<<flush;}}
void extend(U r,int i,int left){if(!left){checknear(r);return;}for(int j=i;j<=(int)isolated.size()-left;j++)extend(r|bit(isolated[j]),j+1,left-1);}
int main(int argc,char**argv){assert(argc==5);ifstream f(argv[1]);U act=0;int area=0;for(int i=0;i<L;i++){auto&t=seed[i];assert(f>>t.n>>t.x>>t.y>>t.w>>t.h);assert(t.n==label(i)&&min(t.w,t.h)==t.n&&max(t.w,t.h)==t.n+1&&t.x>=0&&t.y>=0&&t.x+t.w<=S&&t.y+t.h<=S);area+=t.w*t.h;for(int y=t.y;y<t.y+t.h;y++)for(int x=t.x;x<t.x+t.w;x++)cell[y][x]|=bit(i);for(int j=0;j<i;j++){auto u=seed[j];if(t.x<u.x+u.w&&u.x<t.x+t.w&&t.y<u.y+u.h&&u.y<t.y+t.h){edges.push_back({i,j});act|=bit(i)|bit(j);}}}assert(area==S*S);for(int i=0;i<L;i++)((act&bit(i))?incident:isolated).push_back(i);
for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
for(int y=0;y<S;y++)for(int x=0;x<S;x++)for(int dy:{-1,1})for(int dx:{-1,1}){U c=at(x,y),a=at(x+dx,y),b=at(x,y+dy);if(!(a&~c)||!(b&~c))continue;C q{c,a,b,{}};for(int i=0;i<L;i++)for(int rot=0;rot<2;rot++){int n=label(i),w=n+rot,h=n+1-rot,xx=dx==1?x-w+1:x,yy=dy==1?y-h+1:y;if(xx<0||yy<0||xx+w>S||yy+h>S)continue;U r=requirement(i,xx,yy,w,h);if((a&~r)&&(b&~r))q.req.push_back(r);}sort(q.req.begin(),q.req.end(),[](U a,U b){return pop(a)<pop(b)||(pop(a)==pop(b)&&a<b);});vector<U>m;for(U r:q.req){bool dominated=false;for(U z:m)if(!(z&~r)){dominated=true;break;}if(!dominated)m.push_back(r);}q.req=move(m);corners.push_back(move(q));}
sort(corners.begin(),corners.end(),[](C const&a,C const&b){return a.req.size()<b.req.size();});
// The independently recomputed dynamic corner predicate must agree, not merely imply.
mt19937 rng(381052);int controls=0,yes=0;for(int k=0;k<500;k++){U R=rng();for(auto[i,j]:edges)if(!(R&(bit(i)|bit(j))))R|=bit((rng()%2)?i:j);auto b=residual(R);bool a=screen(R),d=dynamic_corner(b,R);assert(a==d);controls++;yes+=a;}
int k=stoi(argv[2]),lo=stoi(argv[3]),hi=stoi(argv[4]);assert(lo>=0&&lo<hi&&hi<=(1<<incident.size()));U expected=0;for(int s=lo;s<hi;s++){U r=0;for(int j=0;j<(int)incident.size();j++)if(s&(1<<j))r|=bit(incident[j]);bool ok=true;for(auto[i,j]:edges)if(!(r&(bit(i)|bit(j))))ok=false;int left=k-pop(r);if(ok&&left>=0&&left<=(int)isolated.size()){expected+=choose(isolated.size(),left);extend(r,0,left);}}assert(tested==expected);cout<<"radius="<<k<<" range=["<<lo<<","<<hi<<") incident="<<incident.size()<<" corners="<<corners.size()<<" controls="<<controls<<" controls_pass="<<yes<<" tested="<<tested<<" screen_pass="<<pass<<" nodes="<<nodes<<" found="<<found<<endl;}
