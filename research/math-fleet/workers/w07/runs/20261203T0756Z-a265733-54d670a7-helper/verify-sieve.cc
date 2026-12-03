#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <numeric>
#include <vector>
int main() {
  const int limit=720;
  std::vector<int> prime;
  for (int q=2;q<=281;++q) {
    bool ok=true;
    for(int d=2;d*d<=q;++d) if(q%d==0){ok=false;break;}
    if(ok) prime.push_back(q);
  }
  std::vector<std::array<int,720>> power(prime.size()), repunit(prime.size());
  for(size_t z=0;z<prime.size();++z){
    int q=prime[z];power[z][0]=1;repunit[z][0]=0;
    for(int t=1;t<limit;++t){power[z][t]=10*power[z][t-1]%q;repunit[z][t]=(10*repunit[z][t-1]+1)%q;}
  }
  std::puts("n,first_sufficient_prime,survivors_including_repunit_at_281");
  for(int n=4;n<limit;++n){
    std::vector<unsigned> mask(n,1021);
    int first=0, count=0;
    for(size_t z=0;z<prime.size();++z) {
      int q=prime[z];count=1;
      for(int i=0;i<n;++i){
        for(int d=0;d<10;++d) if((mask[i]&(1u<<d)) &&
                (repunit[z][n]+(d-1)*power[z][i])%q==0) mask[i]&=~(1u<<d);
        count+=__builtin_popcount(mask[i]);
      }
      if(first==0 && count<=4*n)first=q;
    }
    if(first==0 || count>4*n)return 1;
    std::printf("%d,%d,%d\n",n,first,count);
  }
}
