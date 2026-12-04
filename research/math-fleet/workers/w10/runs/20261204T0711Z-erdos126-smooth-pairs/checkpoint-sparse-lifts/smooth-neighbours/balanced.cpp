#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>
using W=uint64_t;
const std::vector<W> primes={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
void build(std::vector<W>&v,int j,int end,W cur,W H){
 if(j==end){v.push_back(cur);return;}
 for(;;){build(v,j+1,end,cur,H);if(cur>H/primes[j])break;cur*=primes[j];}
}
int main(int argc,char**argv){
 if(argc!=3)return 2;W y=std::stoull(argv[1]),H=std::stoull(argv[2]);if(y>47||H>10000000000ULL)return 3;
 int end=std::upper_bound(primes.begin(),primes.end(),y)-primes.begin();std::vector<W>s;build(s,0,end,1,H);std::sort(s.begin(),s.end());
 W cand=0,pairs=0;
 for(int i=0;i<end;i++){W p=primes[i];for(W w=p;;){
   if(w>2*y*y*y){
      auto it=std::lower_bound(s.begin(),s.end(),std::max(y*y*y+1,(w+4)/5));
      for(;it!=s.end()&&2*(*it)<w;it++){
         W b=*it;if(b%p==0)continue;cand++;W a=w-b;
         if(std::binary_search(s.begin(),s.end(),a)){std::cout<<a<<' '<<b<<'\n';pairs++;}
      }
   }if(w>H/p)break;w*=p;
 }}
 std::cerr<<"y="<<y<<" prime_power_sum="<<H<<" tested="<<cand<<" balanced="<<pairs<<'\n';
}
