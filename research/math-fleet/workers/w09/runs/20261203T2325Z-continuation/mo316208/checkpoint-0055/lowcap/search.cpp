#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <random>
#include <set>
#include <vector>
using Mask=uint64_t;
const int jump[8]={-6,-20,-6,36,18,4,-30,12};
const int rawout[8]={5,10,17,22,8,-1,-4,-13}, rawin[8]={9,4,-3,-8,2,11,14,23};
Mask bit(int i){return Mask(1)<<i;}
struct Search {
 bool menu=false;
 std::vector<std::array<int,6>> remaining;
 std::set<std::array<int,6>> wirings;
 int T,N,D; std::vector<int> out,in;
 int next[64],chosen[64],wei[64][64],budget,solutions;
 Mask allowed[64];std::mt19937 rng;
 void prepare(int t,int seed){
  T=t;rng.seed(seed);int mx=t+15;std::vector<bool> occupiedOut(mx+1),occupiedIn(mx+1);
  std::array<int,6> p={0,1,2,3,4,5}; do {remaining.push_back(p);} while(std::next_permutation(p.begin(),p.end()));
  for(int k=0;k<8;k++)for(int j=0;j<=8;j++){
   int a=T+rawout[k]+8*j,b=T+rawin[k]+8*j;
   if(a<=mx)occupiedOut[a]=true;
   if(b<=mx)occupiedIn[b]=true;
  }
  for(int a=1;a<=mx;a++){if(!occupiedOut[a])out.push_back(a);if(!occupiedIn[a])in.push_back(a);}
  N=in.size();if(int(out.size())+1!=N||N>=63)std::abort();out.push_back(0);
  for(int j=0;j<N;j++){
   int v=in[j];while(v<=mx+8*36){
    if(v<=mx&&!occupiedOut[v])break;
    v+=jump[(v-T+8*128)%8];if(v<1)std::abort();
   }
   auto ix=std::find(out.begin(),out.end(),v);next[j]=(ix==out.end()?-1:ix-out.begin());
  }
 }
 bool setup(int denom){
  D=denom;Mask targets=0;
  for(int i=0;i<N;i++){
   allowed[i]=0; for(int j=0;j<N;j++){
    int x=out[i],y=in[j],d=x*x-y*y;
    if((x==0|| (d&&D%d==0))&&next[j]!=i){allowed[i]|=bit(j);wei[i][j]=x?D/d:0;}
   }
   if(!allowed[i])return false;
   if(i<N-1)targets|=allowed[i];
  }
  std::fill(chosen,chosen+N,-1);
  return std::popcount(targets)>=N-1;
 }
 bool cycle(int i,int j){
  int v=next[j];while(v>=0){if(v==i)return true;if(chosen[v]<0)break;v=next[chosen[v]];}return false;
 }
 bool useful_wiring(){
  std::array<int,6> entry={in[chosen[N-1]],T+96,T+104,T+112,T+97,T+105}, port{};
  for(int i=0;i<6;i++){
   int v=entry[i],steps=0;
   while(v<T+153||((v-T+256)%8)!=3){
    if(++steps>2000)std::abort();
    auto row=std::find(out.begin(),out.end()-1,v);
    if(row==out.end()-1)v+=jump[(v-T+256)%8];else v=in[chosen[row-out.begin()]];
   }port[i]=((v-T-3)%48)/8;
  }
  if(!wirings.insert(port).second)return false;
  auto old=remaining.size();
  std::erase_if(remaining,[&](const auto &upper){int v=0,count=0;do {v=upper[port[v]];count++;}while(v!=0);return count==6;});
  return old!=remaining.size();
 }
 bool dfs(Mask rows,Mask cols,int cost){
  if(--budget<0)return false;
  if(!rows){if(cost||(menu&&!useful_wiring()))return false;std::cout<<T<<' '<<D<<' '<<in[chosen[N-1]];for(int i=0;i<N-1;i++)std::cout<<' '<<out[i]<<','<<in[chosen[i]];std::cout<<std::endl;return !menu||remaining.empty();}
  int best=128,ix=-1,low=0,high=0;Mask to=0;
  for(Mask q=rows;q;q&=q-1){int i=std::countr_zero(q);Mask s=allowed[i]&cols;if(!s)return false;
   if(std::popcount(s)<best){best=std::popcount(s);ix=i;to=s;}
   int lo=2000000000,hi=-2000000000;for(Mask u=s;u;u&=u-1){int w=wei[i][std::countr_zero(u)];lo=std::min(lo,w);hi=std::max(hi,w);} low+=lo;high+=hi;
  }
  if(cost+low>0||cost+high<0)return false;
  int opts[64],len=0;for(Mask q=to;q;q&=q-1)opts[len++]=std::countr_zero(q);
  std::shuffle(opts,opts+len,rng);
  for(int k=0;k<len;k++){int j=opts[k];if(ix!=N-1&&cycle(ix,j))continue;
   chosen[ix]=j;if(dfs(rows^bit(ix),cols^bit(j),cost+wei[ix][j]))return true;chosen[ix]=-1;if(budget<0)break;
  }return false;
 }
};
int main(int argc,char**argv){int t=atoi(argv[1]),seed=argc>2?atoi(argv[2]):1;int budget=argc>3?atoi(argv[3]):250000;Search s;s.menu=argc>4;s.prepare(t,seed);std::set<int> denoms;
 for(int a=2;a<=256;a*=2)for(int b=1;b<=81;b*=3)for(int c=1;c<=125;c*=5)for(int d=1;d<=49;d*=7)for(int e:{1,11,13,17,19,23,29,11*13,11*17,13*17,11*19})if(1LL*a*b*c*d*e<=16000000){int D=a*b*c*d*e;if(s.setup(D))denoms.insert(D);}
 std::vector<int>ds(denoms.begin(),denoms.end());if(seed>1)std::shuffle(ds.begin(),ds.begin()+std::min(size_t(120),ds.size()),s.rng);
 for(int D:ds){s.setup(D);s.budget=budget;Mask all=bit(s.N)-1;if(s.dfs(all,all,0))return 0;}return 1;
}
