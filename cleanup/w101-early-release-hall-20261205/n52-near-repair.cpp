#define main old_main
#include "radius11-ac.cpp"
#undef main
#include <fstream>
#include <set>
#include <unordered_set>
array<Tile,L> seed;
vector<pair<int,int>> edges; set<U> covers0; unordered_set<U> tested;
void cover(U r){for(auto [i,j]:edges)if(!(r&(bit(i)|bit(j)))){cover(r|bit(i));cover(r|bit(j));return;}covers0.insert(r);}
U counts[33]={},found[33]={};
void checknear(U R){if(!tested.insert(R).second)return;int k=pop(R);counts[k]++;Board b{};for(auto &row:b)row={~U(0),~U(0),~U(0),63};for(int i=0;i<L;i++)if(!(R&bit(i))){auto t=seed[i];assert(fits(b,t.x,t.y,t.w,t.h));flip(b,{i,t.x,t.y,t.w,t.h,0});}ans.clear();if(dfs(b,R)){found[k]++;cout<<"FOUND mask="<<R<<'\n';for(int i=0;i<L;i++)if(!(R&bit(i))){auto t=seed[i];cout<<t.n<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<'\n';}for(auto t:ans)cout<<label(t.i)<<' '<<t.x<<' '<<t.y<<' '<<t.w<<' '<<t.h<<'\n';cout<<"END\n"<<flush;}}
void extend(U r,int i,int left){if(!left){checknear(r);return;}for(int j=i;j<L;j++)if(!(r&bit(j)))extend(r|bit(j),j+1,left-1);}
int main(int argc,char**argv){assert(argc==3);int lim=stoi(argv[2]);assert(lim>=0&&lim<=L);ifstream f(argv[1]);for(int i=0;i<L;i++){auto &t=seed[i];assert(f>>t.n>>t.x>>t.y>>t.w>>t.h);assert(t.n==label(i)&&min(t.w,t.h)==t.n&&max(t.w,t.h)==t.n+1&&t.x>=0&&t.y>=0&&t.x+t.w<=S&&t.y+t.h<=S);for(int j=0;j<i;j++){auto u=seed[j];if(t.x<u.x+u.w&&u.x<t.x+t.w&&t.y<u.y+u.h&&u.y<t.y+t.h)edges.push_back({i,j});}}
 for(int x=0;x<S;x++)for(int w=1;w<=53&&x+w<=S;w++){masks[x][w]=masks[x][w-1];masks[x][w][(x+w-1)/64]|=bit((x+w-1)%64);}
 for(int i=0;i<L;i++){auto t=seed[i];Board b{};flip(b,{i,t.x,t.y,t.w,t.h,0});ans.clear();assert(dfs(b,bit(i)));}Board bad{};bad[0][0]=1;bad[2][0]=1;ans.clear();assert(!dfs(bad,1));nodes=0;
 cover(0);vector<U> minimal;for(U r:covers0){bool m=true;for(U s:covers0)if(s!=r&&(s&r)==s)m=false;if(m)minimal.push_back(r);}cout<<"edges="<<edges.size()<<" minimal_covers="<<minimal.size()<<" controls=33\n";
 for(int k=0;k<=lim;k++){for(U r:minimal)if(pop(r)<=k)extend(r,0,k-pop(r));cout<<"radius="<<k<<" checked="<<counts[k]<<" found="<<found[k]<<" cumulative_nodes="<<nodes<<endl;}}
