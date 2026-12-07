#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <set>
#include <stdexcept>
#include <vector>
using u64=std::uint64_t;
constexpr int W=32;
struct Bits { std::array<u64,W> d{}; };
struct AnchorSearch{
 int model,N,H,q,words,cap,A,window,selected=0,nodes=0,solutions=0;
 std::vector<std::array<int,9>> rows;
 std::vector<std::array<u64,2>> triples;
 std::vector<Bits> compatible;
 std::array<Bits,117> through{};
 std::array<int,117> demand{};
 std::array<int,39> chosen{};
 std::vector<std::array<int,13>> anchors;
 std::set<std::vector<int>> known;
 bool cut=false;
 void read(){
  if(!(std::cin>>model>>N>>H)||N>W*64)throw std::runtime_error("bad header");
  words=(N+63)/64;rows.resize(N);triples.resize(N);compatible.resize(N);
  for(int i=0;i<N;i++)for(int &v:rows[i]){
    if(!(std::cin>>v)||v<0||v>=117)throw std::runtime_error("bad triple");
    triples[i][v/64]|=u64(1)<<(v%64);
    through[v].d[i/64]|=u64(1)<<(i%64);
  }
  anchors.resize(H);for(auto &r:anchors)for(int &x:r)if(!(std::cin>>x)||x<0||x>=N)throw std::runtime_error("bad anchor");
  for(int i=0;i<N;i++)for(int j=0;j<N;j++){
   int c=std::popcount(triples[i][0]&triples[j][0])+std::popcount(triples[i][1]&triples[j][1]);
   if(c<=1)compatible[i].d[j/64]|=u64(1)<<(j%64);
  }
 }
 Bits take(Bits live,int i){
  for(int k=0;k<words;k++)live.d[k]&=compatible[i].d[k];
  for(int t:rows[i]){
   if(--demand[t]<0)throw std::runtime_error("exceeded triple capacity");
   if(demand[t]==0)for(int k=0;k<words;k++)live.d[k]&=~through[t].d[k];
  }
  return live;
 }
 void go(Bits available){
  if(cut)return;
  if(++nodes>cap){cut=true;return;}
  if(selected==39){
   for(int x:demand)if(x)throw std::runtime_error("bad leaf");
   std::vector<int> answer(chosen.begin(),chosen.end());std::sort(answer.begin(),answer.end());solutions++;
   if(known.insert(answer).second){std::cout<<"SOLUTION "<<model<<" "<<A<<" "<<window;for(int x:answer)std::cout<<" "<<x;std::cout<<"\n";}
   return;
  }
  int sz=0;for(int k=0;k<words;k++)sz+=std::popcount(available.d[k]);if(sz<39-selected)return;
  int best=-1,slack=N+1;
  for(int t=0;t<117;t++)if(demand[t]){
   int usable=0;for(int k=0;k<words;k++)usable+=std::popcount(available.d[k]&through[t].d[k]);
   int s=usable-demand[t];if(s<0)return;if(s<slack){best=t;slack=s;}
  }
  if(best<0)throw std::runtime_error("short coverage");
  int v=-1;
  for(int k=0;k<words;k++)if(auto b=available.d[k]&through[best].d[k]){v=k*64+std::countr_zero(b);break;}
  if(v<0)throw std::runtime_error("no admissible value");
  chosen[selected++]=v;go(take(available,v));selected--;
  for(int t:rows[v])demand[t]++;
  if(slack&&!cut){available.d[v/64]^=u64(1)<<(v%64);go(available);}
 }
 void windows(){
  int index=0;
  for(int mask=0;mask<(1<<13);mask++)if(std::popcount(static_cast<unsigned>(mask))==q){
   int sym=mask;bool least=true;
   for(int t=0;t<13;t++){sym=((sym<<1)&8191)|(sym>>12);least&=sym>=mask;}
   if(!least)continue;
   window=index++;
   for(A=0;A<H;A++){
    if(A==0&&window==0)std::cout<<"start "<<model<<" "<<N<<" "<<H<<std::endl;
    demand.fill(3);selected=0;nodes=0;solutions=0;cut=false;
    Bits live;for(int i=0;i<N;i++)live.d[i/64]|=u64(1)<<(i%64);
    bool viable=true;
    for(int t=0;t<13&&viable;t++)if(!(mask&(1<<t))){
     int x=anchors[A][t];
     if(!(live.d[x/64] & (u64(1)<<(x%64))))viable=false;
     if(viable){chosen[selected++]=x;live=take(live,x);}
    }
    if(!viable){std::cout<<"inadmissible "<<model<<" "<<A<<" "<<window<<std::endl;continue;}
    int sz=0;for(int k=0;k<words;k++)sz+=std::popcount(live.d[k]);
    go(live);
    std::cout<<"result "<<model<<" "<<A<<" "<<window<<" "<<sz<<" "<<nodes<<" "<<cut<<" "<<solutions<<std::endl;
   }
  }
  std::cout<<"end "<<model<<" "<<known.size()<<std::endl;
 }
};
int main(int argc,char**argv){
 if(argc!=3)return 2;
 while(std::cin>>std::ws&&!std::cin.eof()){
  AnchorSearch a;a.q=std::stoi(argv[1]);a.cap=std::stoi(argv[2]);a.read();a.windows();
 }
}
