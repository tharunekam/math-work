// Independent forward Rule 30 replay on a 128-position right front.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using word=__uint128_t;
inline word tick(word s){return s^((s<<1)|(s<<2));}
unsigned earliest(word s) {
 auto lo=uint64_t(s);return lo?__builtin_ctzll(lo):64+__builtin_ctzll(uint64_t(s>>64));
}
unsigned gates(word s){
 for(unsigned i=0;i<60;i++){if((s>>(2*i+1))&1)return i;s=tick(s);}
 return 60;
}
int main(int argc,char**argv){
 unsigned maxRank=std::stoul(argv[1]);
 if(maxRank<21||maxRank>38)return 2;
 uint64_t base=1ull<<21,end=1ull<<maxRank;
 word s=1;uint64_t boundary=2;unsigned r=1;
 std::vector<std::pair<uint64_t,unsigned>> data;
 std::vector<uint64_t> baseResidues;
 for(uint64_t t=0;t<=end;++t){
  if(t==boundary){
   unsigned k=earliest(s^1)/2;
   if(r==21){
    if(k!=27||baseResidues!=std::vector<uint64_t>{0,4})return 3;
   }
   if(r>=21){
    std::vector<uint64_t> allowed;
    for(auto [m,g]:data)if(g>=k)allowed.push_back(m);
    std::cout<<r<<" "<<k+1<<" "<<allowed.size();
    for(auto m:allowed)std::cout<<" "<<m;
    std::cout<<std::endl;
   }
   ++r;boundary<<=1;
  }
  auto b=t&(base-1);
  if(t<base||b==0||b==4){
   unsigned g=gates(s);
   if(t<base&&g>=27)baseResidues.push_back(t);
   if(b==0||b==4)data.emplace_back(t,g);
  }
  s=tick(s);
 }
}
