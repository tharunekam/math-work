#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using U=std::uint32_t;
int main(){
  for(int n=2;n<=18;n++){
    U q=1u<<n,M=q-1,red=1;std::vector<U> lg(q),ex(2*M);
    for(;;red+=2){
      U x=1,j=0;do{lg[x]=j;ex[j++]=x;x<<=1;if(x&q)x^=q|red;}while(x!=1&&j<M);
      if(j==M&&x==1)break;
    }
    for(U j=M;j<2*M;j++)ex[j]=ex[j-M];
    for(int k=0;k<n;k++){
      U d=(M-(1u<<k)-1)%M;if(d==0)continue;
      U cnt=2;
      for(U x=2;x<q;x+=2){
        U a=ex[(std::uint64_t(lg[x])*d)%M],b=ex[(std::uint64_t(lg[x^1])*d)%M];
        if((a^b)==1)cnt+=2;
      }
      auto t=std::gcd(n,k);auto l=n/t;int c=t%2?0:2;
      U expected=(l%3==0)?2*(1u<<t)+4-c:2+c;
      if(cnt!=expected)throw std::runtime_error("mismatch");
      std::cout<<n<<" "<<k<<" "<<t<<" "<<l<<" "<<d<<" "<<cnt<<" "<<red<<"\n";
    }
  }
}
