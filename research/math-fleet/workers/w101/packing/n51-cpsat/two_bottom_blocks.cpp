// Mode for the 176-board whose bottom edge is covered by two fully tiled
// guillotine rectangles. A line supplies ID, W, H, U, V, count, node limit,
// the x split, the two anchored heights, then the remaining oblong labels.
// The 126-square must contain at least 12 original pieces (see eleven-complete.json).
// The bottom two rectangles give the initial two plateau heights of the
// 176-board skyline. It has no corner normalization because its anchors
// already fix a frame. Two independent reflection symmetries remain on the
// empty second board. All widths / heights of both residual boards are exact.
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>
using Mask=std::uint32_t;using Bits=std::bitset<177>;
struct Box{int k,x,y,w,h;};
struct Search{
 int n,cut,breakX,firstHeight,secondHeight;std::vector<int> K;std::vector<Bits> L,R;std::array<std::array<unsigned char,68>,34> H{},D{};
 std::vector<Box> path,firstAnswer,secondAnswer;unsigned long long nodes=0,maxNodes,splitStart=0,splitCap=3000000,splitCount=0,pending=0,solvedFirst=0;bool limited=false;
 Search(std::vector<int> ks,unsigned long long max,int xx,int hh,int tt):n(ks.size()),cut(n/2),breakX(xx),firstHeight(hh),secondHeight(tt),K(ks),L(1u<<cut),R(1u<<(n-cut)),maxNodes(max){
  L[0].set(0);R[0].set(176);
  for(Mask m=1;m<L.size();m++){int k=K[__builtin_ctz(m)];auto z=L[m&(m-1)];L[m]=z|(z<<k)|(z<<(k+1));}
  for(Mask m=1;m<R.size();m++){int k=K[cut+__builtin_ctz(m)];auto z=R[m&(m-1)];R[m]=z|(z>>k)|(z>>(k+1));}}
 bool can(Mask m,int v)const{return !v||(L[m&((1u<<cut)-1)]&(R[m>>cut]>>(176-v))).any();}
 bool dfs(int depth,int len,Mask m,int W,int Z,int best,bool fresh){
  if(!m)return true;
  if(++nodes>maxNodes||nodes-splitStart>splitCap){limited=true;return false;}
  auto& h=H[depth];auto& d=D[depth];auto& nh=H[depth+1];auto& nd=D[depth+1];int y=Z,x=0,p=0,idx=-1;
  for(int j=0;j<len;j++){if(!can(m,Z-h[j]))return false;if(h[j]<y){y=h[j];idx=j;x=p;}p+=d[j];}
  if(idx<0)return false;
  for(int i=0;i<len;i++){if(h[i]==Z)continue;int a=0;for(int j=0;j<len;j++){if(h[j]<=h[i])a+=d[j];else if(a){if(!can(m,a))return false;a=0;}}if(a&&!can(m,a))return false;}
  struct Move {int score,k,w,h;Mask next;};std::array<Move,68> opts{};int cnt=0;
  for(Mask t=m;t;t&=t-1){int i=__builtin_ctz(t),k=K[i];Mask rem=m^(1u<<i);
   for(int o=0;o<((fresh&&W==Z)?1:2);o++){int w=k+o,b=k+1-o,top=y+b;
    if(w>d[idx]||top>Z||(((x+w==W&&y==0)||(x==0&&top==Z)||(x+w==W&&top==Z))&&k>best))continue;
    if(!can(rem,d[idx]-w)||!can(rem,Z-top))continue;
    const int sc=k+80*(w==d[idx])+180*(top==Z)+110*(idx&&h[idx-1]==top)+110*(w==d[idx]&&idx+1<len&&h[idx+1]==top);
    opts[cnt++]={sc,k,w,b,rem};}}
  std::sort(opts.begin(),opts.begin()+cnt,[](auto a,auto b){return a.score>b.score;});
  for(int a=0;a<cnt&&!limited;a++){auto v=opts[a];int jn=0;
   auto add=[&](int high,int width){if(jn&&nh[jn-1]==high)nd[jn-1]+=width;else{nh[jn]=high;nd[jn]=width;jn++;}};
   for(int j=0;j<len;j++){if(j==idx){add(y+v.h,v.w);if(d[j]>v.w)add(y,d[j]-v.w);}else add(h[j],d[j]);}
   path.push_back({v.k,x,y,v.w,v.h});if(dfs(depth+1,jn,v.next,W,Z,fresh?v.k:best,false))return true;path.pop_back();
  }return false;
 }
 bool one(Mask m,int w,int h,bool anchored) {
  path.clear();
  if(!anchored){H[0][0]=0;D[0][0]=w;return dfs(0,1,m,w,h,100,true);}
  H[0][0]=firstHeight;D[0][0]=breakX;H[0][1]=secondHeight;D[0][1]=w-breakX;
  if(firstHeight==secondHeight){D[0][0]=w;return dfs(0,1,m,w,h,100,false);}
  return dfs(0,2,m,w,h,100,false);
 }
 void partitions(int W,int Hh,int U,int V){
  if(W*Hh%2||U*V%2)return;int target=W*Hh-breakX*firstHeight-(W-breakX)*secondHeight;
  std::vector<std::vector<Mask>> sums(target+1);std::vector<int> sumA(1u<<cut),sumB(1u<<(n-cut));
  Mask force=0,exclude=0;
  for(int j=0;j<n;j++){int k=K[j];bool fits=false;
   for(int rot=0;rot<2;rot++){const int dx=k+rot,dy=k+1-rot;
     if((dx<=breakX&&dy<=Hh-firstHeight)||(dx<=W-breakX&&dy<=Hh-secondHeight)||(dx<=W&&dy<=Hh-std::max(firstHeight,secondHeight)))fits=true;}
   if(!fits)exclude|=1u<<j;if(k>std::min(U,V)||k+1>std::max(U,V))force|=1u<<j;}
  if(force&exclude)return;
  const Mask lower=(1u<<cut)-1,full=(1u<<n)-1;
  for(Mask a=0;a<sumA.size();a++){if(a){int k=K[__builtin_ctz(a)];sumA[a]=sumA[a&(a-1)]+k*(k+1);}if(sumA[a]<=target&&(a&(force&lower))==(force&lower)&&!(a&exclude))sums[sumA[a]].push_back(a);}
  for(Mask b=0;b<sumB.size()&&nodes<maxNodes;b++){if(b){int k=K[cut+__builtin_ctz(b)];sumB[b]=sumB[b&(b-1)]+k*(k+1);}const Mask up=b<<cut;
    if(sumB[b]>target||(up&force)!=(force&~lower)||(up&exclude))continue;
    for(Mask a:sums[target-sumB[b]]){if(nodes>=maxNodes)return;splitCount++;Mask p=up|a,q=full^p;if(U==126&&V==126&&__builtin_popcount(q)<12)continue;bool swap=__builtin_popcount(p)>__builtin_popcount(q);
      int w1=swap?U:W,h1=swap?V:Hh,w2=swap?W:U,h2=swap?Hh:V;
      limited=false;splitStart=nodes;
      if(one(swap?q:p,w1,h1,!swap)){solvedFirst++;auto onePath=path;limited=false;splitStart=nodes;if(one(swap?p:q,w2,h2,swap)){if(swap){firstAnswer=path;secondAnswer=onePath;}else{firstAnswer=onePath;secondAnswer=path;}return;}}
      if(limited)pending++;
    }
  }
 }
};
int main(){int id,w,h,u,v,n,xx,hh,tt;unsigned long long budget;while(std::cin>>id>>w>>h>>u>>v>>n>>budget>>xx>>hh>>tt){if(n>=31)return 2;std::vector<int> ks(n);for(int& k:ks)std::cin>>k;std::sort(ks.rbegin(),ks.rend());Search s(ks,budget,xx,hh,tt);s.partitions(w,h,u,v);
 std::cout<<id<<" "<<s.nodes<<" "<<s.splitCount<<" "<<s.solvedFirst<<" "<<s.pending<<" "<<(s.nodes>=budget?"UNKNOWN":s.pending?"PARTIAL":"COMPLETE")<<std::endl;
 if(!s.firstAnswer.empty()){std::cout<<"found "<<s.firstAnswer.size();for(const auto& a:{s.firstAnswer,s.secondAnswer})for(const auto& b:a)std::cout<<" "<<b.k<<","<<b.x<<","<<b.y<<","<<b.w<<","<<b.h;std::cout<<std::endl;}
}}
