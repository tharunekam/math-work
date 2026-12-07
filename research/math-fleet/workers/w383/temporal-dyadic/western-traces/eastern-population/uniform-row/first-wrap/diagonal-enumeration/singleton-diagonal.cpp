// Simultaneously check every dyadic return through 2^r on 64 diagonal pairs.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
int main(int argc, char**argv) {
 unsigned end=std::stoul(argv[1]);
 if(end>40)return 2;
 uint64_t a=0,b=1,stop=1;std::vector<std::pair<uint64_t,unsigned>> hit{{0,64}};
 for(unsigned r=1;r<=end;++r) {
   uint64_t next=uint64_t(1)<<r;
   for(uint64_t t=stop;t<=next;++t){
     a^=(a|b)<<1;b^=a|(b<<1);
     if((a&((1ull<<19)-1))==0)hit.emplace_back(t,a?__builtin_ctzll(a):64);
   }
   uint64_t diff=a|((b^1)<<1);unsigned w=diff?__builtin_ctzll(diff):64;
   if(w>=19){
     uint64_t count=0;
     std::vector<uint64_t> residues;
     for(auto [t,zeros]:hit)if(t<next&&w<=zeros){++count;residues.push_back((next-t)%next);}
     std::cout<<r<<" "<<w<<" "<<count;
     if(count<=150)for(auto d:residues)std::cout<<" "<<d;
     std::cout<<std::endl;
   }
   stop=next+1;
 }
}
