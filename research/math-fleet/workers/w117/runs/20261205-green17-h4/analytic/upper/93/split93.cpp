// Exact 93-site 29-red search. Split symmetrically at the forced blue midpoint 46.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>
using U=std::uint64_t;struct Shape{U bits,banned;};
constexpr U all=(U(1)<<46)-1;
std::array<std::vector<Shape>,17> sets;
void visit(U red,U remaining,U banned,int chosen){
 if(chosen>=13)sets[chosen].push_back({red,banned});
 if(chosen==16)return;
 while(remaining){
  if(chosen+std::popcount(remaining)<13)break;
  int p=std::countr_zero(remaining);remaining&=remaining-1;
  U next=remaining,nextBan=banned;
  for(U v=red;v;v&=v-1){int q=std::countr_zero(v),third=2*p-q;if(third<46)next&=~(U(1)<<third);else if(third>46)nextBan|=U(1)<<(92-third);}
  visit(red|(U(1)<<p),next,nextBan,chosen+1);
 }
}
int main(){
 visit(1,all&~U(1),0,1);
 for(int k=13;k<=16;k++)std::cerr<<"k="<<k<<" shapes="<<sets[k].size()<<std::endl;
 for(auto [a,b]:{std::pair{16,13},std::pair{15,14}}){
  U pairs=0;
  for(auto l:sets[a])for(auto r:sets[b]){
   if((l.banned&r.bits)||(r.banned&l.bits))continue;
   if(++pairs<=5){std::cout<<"model "<<a<<" "<<b;for(int j=0;j<93;j++)if((j<46&&((l.bits>>j)&1))||(j>46&&((r.bits>>(92-j))&1)))std::cout<<' '<<j;std::cout<<'\n';}
  }
  std::cout<<"pair "<<a<<','<<b<<" solutions "<<pairs<<std::endl;
 }
}
