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

U nodes=0, leaves=0, dead=0;std::array<U,46> graph{};
void search(U selected,U avail,int need){
 nodes++;if(!need){leaves++;return;}
 while(std::popcount(avail)>=need){
  int p=std::countr_zero(avail);avail&=avail-1;U next=avail&~graph[p];
  for(U v=selected;v;v&=v-1){int q=std::countr_zero(v),u=2*p-q;if(u<46)next&=~(U(1)<<u);}
  search(selected|(U(1)<<p),next,need-1);
 }
 dead++;
}
int main(){
 visit(1,all&~U(1),0,1);
 for(auto [a,b]:{std::pair{16,13},std::pair{15,14}}){
  nodes=leaves=dead=0;for(auto l:sets[a]){
   graph.fill(0);
   for(int q=0;q<46;q++)for(U v=l.bits;v;v&=v-1){int x=std::countr_zero(v),sum=92-x+q;if(!(sum%2)&&sum/2<46)graph[q]|=1ULL<<(sum/2);}
   U avail=all&~l.banned&~graph[0]&~1ULL;
   search(1,avail,b-1);
  }
  std::cout<<a<<','<<b<<" roots="<<sets[a].size()<<" search_nodes="<<nodes<<" terminal="<<leaves<<std::endl;
 }
}
