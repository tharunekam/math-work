#include <array>
#include <cstdint>
#include <iostream>
#include <vector>
int main() {
 for(auto [q,per]:std::vector<std::pair<int,int>>{{8,8},{16,16},{27,9},{81,27},{7,7},{49,49},{13,13},{19,19},{31,31},{37,37},{43,43}}) {
  std::vector<int> cube(6*q+256);
  for(int i=0;i<int(cube.size());i++) cube[i]=int64_t(i)*i*i%q;
  for(auto K:std::vector<std::array<int,4>>{{12,6,6,6},{6,6,6,12}}) {
   bool ok=false;
   for(int t=0;t<per&&!ok;++t)for(int a=0;a<per&&!ok;++a)for(int b=0;b<per&&!ok;++b){
    auto check=[&](int r,int c,int m) {
     const int n=((r+c-t-m)%q+2*q)%q;
     return (cube[n]+cube[t]-cube[r]-cube[c])%q==0;
    };
    if(!check(a,b,K[0]))continue;
    for(int c=0;c<per&&!ok;++c) {
     if(!check(a,c,K[0]+K[1]))continue;
     for(int d=0;d<per&&!ok;++d)
      if(check(d,b,K[0]+K[2])&&check(d,c,K[0]+K[1]+K[2]+K[3]))ok=true;
    }
   }
   std::cout<<q<<' '<<K[0]<<' '<<ok<<'\n';
  }
 }
}
