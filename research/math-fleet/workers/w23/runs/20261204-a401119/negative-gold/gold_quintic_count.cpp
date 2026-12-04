#include <cstdint>
#include <iostream>
#include <array>
#include <vector>
#include <algorithm>
using U=std::uint32_t;
int main(){
 for(int n: {2,6,10,14,18,22}){
 U q=1u<<n,M=q-1,red=1;
 std::vector<U> lg(q),ex(2*M);
 for(;;red+=2){U x=1,j=0;do{lg[x]=j;ex[j++]=x;x<<=1;if(x&q)x^=q|red;}while(x!=1&&j<M);if(j==M&&x==1)break;}
 for(U j=M;j<2*M;j++)ex[j]=ex[j-M];
 std::vector<unsigned char> cnt(q);
 U d=(M-5%M)%M;
 auto f=[&](U x){return x==0?0:ex[(std::uint64_t(lg[x])*d)%M];};
 auto der=[&](U x){return f(x)^f(x^1);};
 for(U x=0;x<q;x+=2)++cnt[der(x)];
 U b=std::max_element(cnt.begin(),cnt.end())-cnt.begin();
 std::cout<<n<<" "<<red<<" "<<d<<" "<<2*cnt[b]<<" "<<b;
 for(U x=0;x<q;x+=2)if(der(x)==b)std::cout<<" "<<x;
 std::cout<<"\n";
 }
}
