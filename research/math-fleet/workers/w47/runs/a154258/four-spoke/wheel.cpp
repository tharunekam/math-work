#include <algorithm>
#include <cassert>
#include <fstream>
#include <iostream>
#include <numeric>
#include <vector>
int main(){
 constexpr int M=15015, N=5760;
 std::vector<int> minh(N+1,M+1);
 int units=0;
 for(int d=0;d<M;++d){
  if(std::gcd(d,M)!=1)continue;
  ++units;
  int j=0;
  for(int h=1;h<=M;++h){
   int v=(2*h*d)%M;
   for(int sign : {-1,1}){
    int p=(v+sign+M)%M;
    if(std::gcd(p,M)!=1)continue;
    int r=p%5;
    if(sign==1 ? (r!=1&&r!=4):(r!=2&&r!=3))continue;
    assert(++j<=N);
    minh[j]=std::min(minh[j],h);
   }
  }
  assert(j==N);
 }
 assert(units==5760);
 std::ofstream out("wheel-min.csv");
 out<<"j,min_h\n";
 for(int j=1;j<=N;++j){assert(minh[j]<=M);out<<j<<","<<minh[j]<<"\n";}
 // Find a universal rank threshold j0 with p_j >= (a/b) j(D-1).
 // Periodicity extends the first-block lower bounds if 2*b*M>=a*N.
 // In the first subsequent block check all r, including r<j0.
 for(auto [a,b]:std::vector<std::pair<int,int>>{{2,1},{3,1},{7,2},{4,1},{9,2},{5,1}}){
  assert(2*b*M>=a*N);
  int j0=1;
  for(int r=1;r<=N;++r){
   if(2*b*minh[r]<a*r)j0=r+1;
   assert(2*b*(M+minh[r])>=a*(N+r));
  }
  std::cout<<a<<"/"<<b<<" threshold="<<j0<<"\n";
 }
 std::cout<<"units="<<units<<" candidate ranks="<<N<<"\n";
}
