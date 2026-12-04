#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <random>
#include <queue>
#include <unordered_map>
#include <vector>
using namespace std;
using U=__uint128_t;
U sw(U x){U low=(~U(0))/3;return ((x&low)<<1)|((x>>1)&low);}
struct Hash{size_t operator()(U x)const{uint64_t a=x,b=x>>64;a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;b=(b^(b>>27))*0x94d049bb133111ebULL;return a^(b*0x9e3779b97f4a7c15ULL);}};
struct Tile{U mask;vector<pair<int,int>> arcs;};
struct State{U mask;unsigned par;unsigned short tile,p;unsigned char side;};
int occupancy(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
bool complementary(U x,int k){
 if(k>64 || k%2 || (k<64 && (x>>(2*k))))return false;
 for(int i=0;i<k/2;i++)if((((x>>(2*i))^(x>>(2*(k-1-i))))&3)!=3)return false;
 return true;
}
U target=(U(0x100816189f1eff9ULL));
int targetSpan(){
 int w=0;for(U x=target;x;x>>=2)w++;return w;
}
U opposite(U z){U out=0;while(z){out=(out<<2)|(3^(z&3));z>>=2;}return out;}
long long degreeCovers=0;vector<pair<int,int>>fixedEdges;
bool inspect(unsigned left,unsigned right,const vector<State>&st,const vector<Tile>&tiles,int roof){
 int cut=roof-targetSpan()+1,C=cut+23;
 if(C<24||C%2)return false;
 vector<int>next(roof+1,-1),prev(roof+1,-1);vector<pair<int,int>>edges;for(auto [a,b]:fixedEdges){if(max(a,b)>roof)return false;next[a]=b;prev[b]=a;edges.emplace_back(a,b);}
 for(int side=0;side<2;side++){
  auto q=side?right:left;
  while(q>=2){
   auto v=st[q];auto p=st[v.par].p;
   for(auto[a,b]:tiles[v.tile].arcs){
    a+=p;b+=p;if(side){a=roof-a;b=roof-b;}
    if(a<0||a>roof||b<0||b>roof||next[a]>=0||prev[b]>=0)return false;
    next[a]=b;prev[b]=a;edges.emplace_back(a,b);
   }q=v.par;
  }
 }
 for(int i=0;i<=roof;i++){
  bool a=i<cut?i>0:bool(target&(U(1)<<(2*(i-cut))));
  bool b=i<cut?true:bool(target&(U(2)<<(2*(i-cut))));
  if(a!=(next[i]>=0)||b!=(prev[i]>=0))return false;
 }
 degreeCovers++;
 vector<char>visited(roof+1);
 for(int i=0;i<=roof;i++)if(prev[i]<0){for(int j=i;j>=0;j=next[j]){if(visited[j])return false;visited[j]=1;}}
 for(int i=0;i<=roof;i++)if(!visited[i] && next[i]>=0)return false;
 cout<<"SAT "<<C<<"\n";for(auto[a,b]:edges)cout<<a<<" "<<b<<"\n";return true;
}
int main(){
 int count,seed,cap,limit,depthLimit,g,h,window;cin>>count>>seed>>cap>>limit>>depthLimit>>g>>h>>window;
 auto until=chrono::steady_clock::now()+chrono::seconds(limit);
 vector<Tile>tiles;
 for(int k=0;k<count;k++){
  int size;cin>>size;bool odd=size<0;size=abs(size);vector<int> ds(size);int m=0;
  for(auto&d:ds){cin>>d;m=max(m,abs(d));}if(m>(odd?63:31))continue;
  for(int sign:{-1,1}){
   Tile t{0,{}};
   for(int d:ds){
    int a=(m+sign*d)/(odd?2:1),b=(m-sign*d)/(odd?2:1);
    t.mask|=(U(1)<<(2*a))|(U(1)<<(2*b+1));t.arcs.push_back({a,b});
   }
   tiles.push_back(t);
  }
 }
 mt19937 rng(seed);shuffle(tiles.begin(),tiles.end(),rng);
 vector<int> options[2];for(int i=0;i<(int)tiles.size();i++)for(int j=0;j<2;j++)if((tiles[i].mask>>j)&1)options[j].push_back(i);
 vector<vector<U>> can(window);
 for(int pos=0;pos<window;pos++)for(const auto&tile:tiles)for(int sh=0;sh<=pos/2;sh++)
  if(tile.mask&(U(1)<<(pos-2*sh)))can[pos].push_back(tile.mask<<(2*sh));
 for(auto&cl:can)sort(cl.begin(),cl.end(),[](U a,U b){return occupancy(a)<occupancy(b);});
 auto extendible=[&](U M){
  for(int pos=0;pos<window;pos++)if(!(M&(U(1)<<pos))){
   bool has=false;for(U t:can[pos])if(!(t&M)){has=true;break;}if(!has)return false;
  }return true;
 };
 U left=1;U right=opposite(target);int firstp=0;int offset=g-1;
 for(auto [x,y]:vector<pair<int,int>>{{45,0},{21,24},{25,20},{27,18}}){
  x+=offset;y+=offset;if(offset%2)swap(x,y);
  if(x==0)return 2;fixedEdges.emplace_back(x,y);
  left|=(U(1)<<(2*x))|(U(2)<<(2*y));
 }
 while((left&3)==3){left>>=2;firstp++;}
 vector<State>states{{left,0,0,(unsigned short)firstp,0},{right,0,0,0,1}};
 unordered_map<U,unsigned,Hash> known[2][2];known[0][firstp&1].emplace(left,0);known[1][0].emplace(right,1);
 int maxp=0,meets=0;unsigned i=0;
 priority_queue<pair<double,unsigned>> heap[2];heap[0].push({0,0});heap[1].push({0,1});
 for(;(!heap[0].empty()||!heap[1].empty()) && (int)states.size()<cap;i++){
  if(!(i&255) && chrono::steady_clock::now()>until)break;
  int side=i&1;if(heap[side].empty())side=1-side;
  unsigned parent=heap[side].top().second;heap[side].pop();auto st=states[parent];
  if(st.p>depthLimit)continue;
  for(auto t:options[int((st.mask&1)!=0)]){
   if(tiles[t].mask&st.mask)continue;
   U mask=st.mask|tiles[t].mask;int p=st.p;
   while((mask&3)==3){mask>>=2;p++;}
   U opp=0,temp=mask;int width=0;while(temp){opp=(opp<<2)|(3^(temp&3));temp>>=2;width++;}
   bool fresh=extendible(mask) && known[st.side][p&1].emplace(mask,states.size()).second;
   bool appended=false;
   if(fresh){
    double noise=double(rng())/rng.max();
    int occ=occupancy(mask);
    double score=3*p - 0.2*width + 0.35*occ + 13*noise;
    heap[st.side].push({score,states.size()});
    states.push_back({mask,parent,(unsigned short)t,(unsigned short)p,st.side});appended=true;maxp=max(maxp,p);}
   int par=(p+width-targetSpan()+23)&1;
   auto jt=known[1-st.side][par].find(opp);
   if(jt!=known[1-st.side][par].end()){
    unsigned j=jt->second;int roof=p+states[j].p+width-1;
    if(roof-targetSpan()+1>=1){
     if(!appended){states.push_back({mask,parent,(unsigned short)t,(unsigned short)p,st.side});appended=true;}
     meets++;if(inspect(st.side?j:states.size()-1,st.side?states.size()-1:j,states,tiles,roof))return 0;
    }
   }
   if(!fresh&&appended)states.pop_back();
  }
 }
 cout<<(heap[0].empty()&&heap[1].empty()?"CLOSED":"UNKNOWN")<<" states="<<states.size()<<" expanded="<<i<<" maxp="<<maxp<<" meets="<<meets<<" degree_covers="<<degreeCovers<<"\n";
}
