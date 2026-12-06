#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using Mask=unsigned;
int main(){
 std::vector<std::pair<int,int>> pairs;std::vector<std::array<int,3>> triples;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){pairs.emplace_back(i,j);for(int k=j+1;k<5;k++)triples.push_back({i,j,k});}
 std::uint64_t orientations=0,repairs=0,weighted=0;
 auto find=[&](const std::array<Mask,5>& r,std::array<int,3> t){
   int a=-1;for(int i:t){Mask other=0;for(int j:t)if(i!=j)other|=1u<<j;
    if((r[i]&other)==other){if(a!=-1)throw std::runtime_error("two fork centres");a=i;}}
   return a;
 };
 for(int enc=0;enc<59049;enc++){
  int q=enc;std::array<Mask,5> r{};
  for(auto[i,j]:pairs){int d=q%3;q/=3;if(d==1)r[i]|=1u<<j;if(d==2)r[j]|=1u<<i;}
  ++orientations;
  for(auto t:triples){
   int a=find(r,t);if(a<0)continue;++repairs;
   int b=-1,c=-1;for(int j:t)if(j!=a){if(b<0)b=j;else c=j;}
   for(int xb=1;xb<=2;xb++)for(int xc=1;xc<=2;xc++)for(int xa=1;xa<=2;xa++){
    auto repaired=r;int j=xb<=xc?b:c;repaired[a]^=1u<<j;
    if(find(repaired,t)!=-1||3*xa*xa*std::min(xb,xc)>6*xa*xb*xc)throw std::runtime_error("failed gain");
    for(auto u:triples)if(find(repaired,u)!=-1&&find(r,u)==-1)throw std::runtime_error("new fork");
    ++weighted;
   }
  }
 }
 std::uint64_t families=0,tests=0,maximal=0;
 for(Mask H=0;H<16;H++){
  if(H==15)continue;
  ++families;
  for(Mask L=0;L<64;L++){
   bool F[5][5][5]={};
   int ti=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++)for(int k=j+1;k<4;k++,ti++)F[i][j][k]=H>>ti&1;
   int pi=0;for(int i=0;i<4;i++)for(int j=i+1;j<4;j++,pi++)F[i][j][4]=L>>pi&1;
   auto face=[&](int i,int j,int k){int a[3]={i,j,k};std::sort(a,a+3);return F[a[0]][a[1]][a[2]];};
   auto blocker=[&](int n,int i,int j,int k){for(int w=0;w<n;w++)if(w!=i&&w!=j&&w!=k&&face(i,j,w)&&face(i,k,w)&&face(j,k,w))return true;return false;};
   bool free=true;for(auto t:triples)if(face(t[0],t[1],t[2])&&blocker(5,t[0],t[1],t[2]))free=false;
   if(!free)continue;++tests;
   bool expected=true,rule=true;
   for(auto t:triples){auto[i,j,k]=t;if(face(i,j,k))continue;
    expected&=blocker(5,i,j,k);
    if(k<4)rule&=blocker(4,i,j,k)||(face(i,j,4)&&face(i,k,4)&&face(j,k,4));
    else{bool hit=false;for(int w=0;w<4;w++)if(w!=i&&w!=j&&face(i,j,w)&&face(i,w,4)&&face(j,w,4))hit=true;rule&=hit;}
   }
   if(expected!=rule)throw std::runtime_error("saturated extension mismatch");maximal+=expected;
  }
 }
 std::cout<<"{\"orientations\":"<<orientations<<",\"fork_support_repairs\":"<<repairs<<",\"weighted_repairs\":"<<weighted
  <<",\"four_vertex_parents\":"<<families<<",\"free_five_vertex_lifts\":"<<tests<<",\"saturated_lifts\":"<<maximal<<"}\n";
}
