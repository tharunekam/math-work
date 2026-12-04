#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <queue>
#include <random>
#include <tuple>
#include <unordered_map>
#include <vector>
using namespace std;
using U=__uint128_t;
int pop(U x){return __builtin_popcountll((uint64_t)x)+__builtin_popcountll((uint64_t)(x>>64));}
struct Tile {U mask;int type,par;};
struct Key {U mask;unsigned meta;bool operator==(const Key &y)const{return mask==y.mask&&meta==y.meta;}};
struct Hash {size_t operator()(Key k)const{uint64_t a=k.mask,b=k.mask>>64;a=(a^(a>>30))*0xbf58476d1ce4e5b9ULL;b=(b^(b>>27))*0x94d049bb133111ebULL;return a^(b*0x9e3779b97f4a7c15ULL)^(k.meta*0xd6e8feb86659fd93ULL);}};
struct Node {U mask;int parent,tile,off,counts,side;};
U opposite(U x,int &w){U y=0;w=0;while(x){y=(y<<2)|(3^(x&3));x>>=2;w++;}return y;}
int main(){
 ios::sync_with_stdio(false);cin.tie(nullptr);
 int count,seed,secs,cap,window,partition;cin>>count>>seed>>secs>>cap>>window>>partition;
 vector<Tile>tiles;vector<int> options[2][2][2];mt19937 rng(seed);
 for(int i=0;i<count;i++){int type,par,k;cin>>type>>par>>k;U m=0;while(k--){int b;cin>>b;m|=U(1)<<b;}
  tiles.push_back({m,type,par});
  for(int side=0;side<2;side++)for(int p=0;p<2;p++)for(int b=0;b<2;b++){
   if((par<0||((p^side)==par))&&((m>>b)&1))options[side][p][b].push_back(i);}}
 for(auto &v:options)for(auto &g:v)for(auto &h:g)shuffle(h.begin(),h.end(),rng);
 const int inc[]={0,1,4,16,32}; const int total=3+8+16+32;
 auto good=[&](int flags,int cls){if(!cls)return true;
   if(cls==1)return (flags&3)<3;if(cls==2)return ((flags>>2)&3)<2;return !(flags&inc[cls]);};
 struct May {U mask;int type;};
 vector<vector<May>>can[2][2];
 for(int side=0;side<2;side++)for(int p=0;p<2;p++){
   auto &a=can[side][p];a.resize(window);
   for(int j=0;j<window;j++)for(auto t:tiles)for(int h=0;h<=j/2;h++){
     if((t.par<0||t.par==(side^p^(h&1)))&&((t.mask>>(j-2*h))&1))a[j].push_back({t.mask<<(2*h),t.type});}
   for(auto&l:a)sort(l.begin(),l.end(),[](auto x,auto y){return (x.type?20:0)+pop(x.mask)<(y.type?20:0)+pop(y.mask);});
 }
 auto extendible=[&](int side,int p,U m,int flags){for(int j=0;j<window;j++)if(!((m>>j)&1)){
   bool canfill=false;for(auto t:can[side][p][j])if(!(t.mask&m)&&good(flags,t.type)){canfill=true;break;}if(!canfill)return false;}return true;};
 int w0;U right=opposite(U(0x100816189f1eff9ULL),w0);
 vector<Node>states{{0,-1,-1,0,0,0},{right,-1,-1,0,0,1}};
 unordered_map<Key,int,Hash>seen[2];priority_queue<pair<double,int>>q[2];
 for(int side=0;side<2;side++){seen[side][{states[side].mask,0}]=side;q[side].push({0,side});}
 auto deadline=chrono::steady_clock::now()+chrono::seconds(secs);
 int steps=0,meets=0,maxp=0;
 while((!q[0].empty()||!q[1].empty())&&(int)states.size()<cap&&meets<30){
  if((++steps&255)==0&&chrono::steady_clock::now()>deadline)break;
  int side=steps&1;if(q[side].empty())side=1-side;
  int id=q[side].top().second;q[side].pop();auto st=states[id];if(st.off>300)continue;
  for(int ti:options[side][st.off&1][int(st.mask&1)]){
   auto t=tiles[ti];if((st.mask&t.mask)||!good(st.counts,t.type))continue;
   int flags=st.counts+inc[t.type],p=st.off;
   // Optional partition presets control which end lays rare slots.
   if(partition==1 && ((side==1 && t.type>=3)||(side==0 && ((flags&3)>2||((flags>>2)&3)>1))))continue;
   if(partition==2 && ((side==0&&t.type==4)||(side==1&&t.type==3)))continue;
   U m=st.mask|t.mask;while((m&3)==3){m>>=2;p++;}
   int w;U opp=opposite(m,w);
   auto hit=seen[1-side].find({opp,(unsigned)(((total-flags)<<1)|((p+w)&1))});
   if(hit!=seen[1-side].end()){
    int other=hit->second,roof=p+states[other].off+w-1,C=roof-5;
    if(C>=24&&!(C&1)){
      vector<tuple<int,int,int>>moves{{side,st.off,ti}};
      for(int i=id;i>=2;i=states[i].parent){auto a=states[i];moves.emplace_back(a.side,states[a.parent].off,a.tile);}
      for(int i=other;i>=2;i=states[i].parent){auto a=states[i];moves.emplace_back(a.side,states[a.parent].off,a.tile);}
      cout<<"MATCH "<<C<<' '<<moves.size()<<'\n';for(auto [s1,o,i]:moves)cout<<s1<<' '<<o<<' '<<i<<'\n';meets++;
    }
   }
   Key key{m,(unsigned)((flags<<1)|(p&1))};
   if(seen[side].count(key)||!extendible(side,p&1,m,flags))continue;
   int cid=states.size();states.push_back({m,id,ti,p,flags,side});seen[side][key]=cid;
   int used=(flags&3)+((flags>>2)&3)+__builtin_popcount((unsigned)(flags>>4));
   double score=2.5*p-0.23*w+0.14*pop(m)-(rng()%2100)/100.0-0.9*abs(used-3);
   q[side].push({score,cid});maxp=max(maxp,p);
  }
 }
 cout<<"RESULT "<<steps<<' '<<states.size()<<' '<<meets<<' '<<maxp<<'\n';
}
