#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
using U=uint64_t;
constexpr int w=10;
struct Bits{std::array<U,w> x{};};
struct C3{
 int model,n,W,depth=0;uint64_t cap,nodes=0,solutions=0;bool cut=false;
 std::vector<std::array<std::array<U,2>,3>> sets;
 std::vector<std::vector<std::pair<int,int>>> load;
 std::vector<Bits> comp;
 std::array<std::array<Bits,4>,117> weight{};
 std::array<int,117> demand{},active{};
 std::array<int,13> select{};
 void init(){
  W=(n+63)/64;if(W>w)throw std::runtime_error("dimension");
  sets.resize(n);load.resize(n);comp.resize(n);
  std::vector<std::array<int,117>> counts(n);
  for(int i=0;i<n;i++){
   for(int r=0;r<3;r++)for(int j=0;j<9;j++){
    int t;std::cin>>t;if(t<0||t>=117)throw std::runtime_error("triple");
    sets[i][r][t/64]|=U(1)<<(t%64);counts[i][t]++;
   }
   for(int t=0;t<117;t++)if(int m=counts[i][t]){
    load[i].push_back({t,m});weight[t][m].x[i/64]|=U(1)<<(i%64);
   }
  }
  for(int t=0;t<117;t++){
   active[t]=1;
   for(int p=0;p<t;p++)if(weight[p][1].x==weight[t][1].x&&weight[p][2].x==weight[t][2].x&&weight[p][3].x==weight[t][3].x){active[t]=0;break;}
  }
  for(int i=0;i<n;i++)for(int j=0;j<i;j++){
   bool good=true;for(auto &a:sets[i])for(auto &b:sets[j])
    if(std::popcount(a[0]&b[0])+std::popcount(a[1]&b[1])>1)good=false;
   if(good){comp[i].x[j/64]|=U(1)<<(j%64);comp[j].x[i/64]|=U(1)<<(i%64);}
  }
  demand.fill(3);
 }
 Bits take(Bits available,int i){
  for(int h=0;h<W;h++)available.x[h]&=comp[i].x[h];
  for(auto [t,m]:load[i]){
   demand[t]-=m;if(demand[t]<0)throw std::runtime_error("negative demand");
   if(active[t])for(int e=demand[t]+1;e<=3;e++)for(int h=0;h<W;h++)available.x[h]&=~weight[t][e].x[h];
  }
  return available;
 }
 int size(Bits a){int c=0;for(int h=0;h<W;h++)c+=std::popcount(a.x[h]);return c;}
 void visit(Bits av){
  if(nodes>=cap){cut=true;return;}nodes++;
  if(depth==13){
   for(int d:demand)if(d)throw std::runtime_error("incomplete");
   std::cout<<"solution "<<model;for(int i:select)std::cout<<" "<<i;std::cout<<std::endl;solutions++;return;
  }
  if(size(av)<13-depth)return;
  int best=-1,slack=n*3+1;
  for(int t=0;t<117;t++)if(active[t]&&demand[t]){
   int total=0;for(int e=1;e<=demand[t];e++)for(int h=0;h<W;h++)total+=e*std::popcount(av.x[h]&weight[t][e].x[h]);
   int s=total-demand[t];if(s<0)return;if(s<slack){slack=s;best=t;}
  }
  int i=-1;
  for(int e=demand[best];e&&i<0;e--)for(int h=0;h<W&&i<0;h++)if(auto b=av.x[h]&weight[best][e].x[h])i=64*h+std::countr_zero(b);
  if(i<0)throw std::runtime_error("no value");
  select[depth++]=i;visit(take(av,i));depth--;
  for(auto [t,m]:load[i])demand[t]+=m;
  if(slack&&!cut){av.x[i/64]^=U(1)<<(i%64);visit(av);}
 }
 void run(){init();Bits av;for(int i=0;i<n;i++)av.x[i/64]|=U(1)<<(i%64);visit(av);
  std::cout<<"result "<<model<<" "<<n<<" "<<nodes<<" "<<cut<<" "<<solutions<<std::endl;
 }
};
int main(int ac,char** args){if(ac!=2)return 2;int k,n;while(std::cin>>k>>n){C3 s;s.model=k;s.n=n;s.cap=std::stoull(args[1]);s.run();}}
