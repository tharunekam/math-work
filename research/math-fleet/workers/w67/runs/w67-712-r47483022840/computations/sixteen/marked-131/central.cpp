#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Mask=unsigned;
int pc(Mask s){return std::popcount(s);}
int first(Mask s){return std::countr_zero(s);}
constexpr int n=11,rr=4,oo=7,full=(1<<n)-1;
using Rows=std::array<Mask,n>;
std::array<std::array<int,rr>,rr> pairid{};
std::array<unsigned char,1<<6> tau{};
struct Family{
 std::array<Rows,n> L{};std::array<int,n>d{};int E=0;
 Family(std::string w){int t=0;for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int k=j+1;k<n;k++){
  if(w.at(t++)=='0')continue;E++;d[i]++;d[j]++;d[k]++;
  L[i][j]|=1u<<k;L[j][i]|=1u<<k;L[i][k]|=1u<<j;L[k][i]|=1u<<j;L[j][k]|=1u<<i;L[k][j]|=1u<<i;
 }if(E<100||E>102)throw std::invalid_argument("wrong ordinary order-eleven edge count");}
};
struct Edge{int a,b;Mask colors;};
bool packing(std::vector<Edge>&es,std::array<Mask,rr>&used,int k,int need){
 if(!need)return true;if(int(es.size())-k<need)return false;
 int rank=8,j0=k;
 for(int j=k;j<int(es.size());j++){auto& e=es[j];int z=pc(e.colors&~(used[e.a]|used[e.b]));if(z<rank){rank=z;j0=j;if(!rank)break;}}
 std::swap(es[k],es[j0]);auto e=es[k];
 for(Mask s=e.colors&~(used[e.a]|used[e.b]);s;s&=s-1){
  Mask v=s&-s;used[e.a]|=v;used[e.b]|=v;if(packing(es,used,k+1,need-1))return true;used[e.a]^=v;used[e.b]^=v;
 }
 if(packing(es,used,k+1,need))return true;std::swap(es[k],es[j0]);return false;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;int wanted=std::stoi(argv[1]);
 int q=0;for(int a=0;a<rr;a++)for(int b=a+1;b<rr;b++)pairid[a][b]=pairid[b][a]=q++;
 std::array<Mask,1<<rr> inside{};
 for(Mask s=1;s<1u<<rr;s++){int a=first(s);Mask rest=s&(s-1);inside[s]=inside[rest];for(Mask z=rest;z;z&=z-1)inside[s]|=1u<<pairid[a][first(z)];}
 for(Mask g=0;g<1u<<6;g++){int best=0;for(Mask s=0;s<1u<<rr;s++)if(!(inside[s]&g))best=std::max(best,pc(s));tau[g]=rr-best;}
 std::string w;unsigned long long rows=0,flags=0,degree_ok=0,packed=0,searched=0,Schecked=0,candidates=0;
 while(std::getline(std::cin,w)){
  Family f(w);int required=wanted-f.E,omissions=34-required;
  for(Mask O=(1u<<oo)-1;O<1u<<n;){
   Mask low=O&-O,next=O+low,advance=next|((next^O)/low>>2);flags++;
   std::array<int,oo>a{};std::array<int,rr>b{};int ia=0,ib=0;bool ok=true;
   for(int i=0;i<n;i++){if(O>>i&1){a[ia++]=i;if(f.d[i]+4<wanted-99)ok=false;}else{b[ib++]=i;if(f.d[i]+10<wanted-97)ok=false;}}
   if(ok){
    degree_ok++;std::vector<Edge>es;std::array<Mask,oo>linkO{};std::vector<Mask>bad;
    for(int j=0;j<rr;j++)for(int k=j+1;k<rr;k++){
     auto colors=O&f.L[b[j]][b[k]];if(colors)es.push_back({j,k,colors});
     for(int i=0;i<oo;i++)if(colors>>a[i]&1)linkO[i]|=1u<<pairid[j][k];
     for(int l=k+1;l<rr;l++)if(f.L[b[j]][b[k]]>>b[l]&1)bad.push_back((1u<<pairid[j][k])|(1u<<pairid[j][l])|(1u<<pairid[k][l]));
    }
    std::array<Mask,rr>used{};
    if(packing(es,used,0,omissions+1))packed++;
    else{
     searched++;for(Mask S=0;S<(1u<<6);S++){
      int cost=6-pc(S);if(cost>omissions)continue;bool legal=true;
      for(auto t:bad)if((S&t)==t){legal=false;break;}if(!legal)continue;
      for(int i=0;i<oo;i++){
       int need=tau[S&linkO[i]];if(f.d[a[i]]+4-need<wanted-99){legal=false;break;}
       cost+=need;if(cost>omissions){legal=false;break;}
      }
      Schecked++;
      if(legal){candidates++;if(candidates<=20)std::cout<<rows<<'\t'<<O<<'\t'<<S<<'\t'<<cost<<'\n';break;}
     }
    }
   }
   O=advance;
  }rows++;
 }
 std::cerr<<"parents="<<rows<<" flags="<<flags<<" degree_ok="<<degree_ok<<" packed="<<packed<<" searched="<<searched<<" legal_or_cost_pruned_S="<<Schecked<<" candidate_flags="<<candidates<<"\n";
}
