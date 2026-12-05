// Second full-box enumeration, using smallest prime factors and kernel recurrence.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
struct E {std::uint64_t lo;unsigned hi,id;};
int main(int argc,char**v){
  if(argc!=2)return 2;unsigned N=std::stoul(v[1]);if(N==0||N>10000000)return 2;
  unsigned M=8*N+1;std::vector<unsigned> a(M+1);
  for(unsigned p=2;std::uint64_t(p)*p<=M;p++)if(!a[p])
    for(unsigned j=p*p;j<=M;j+=p)if(!a[j]) a[j]=p;
  a[1]=1;
  for(unsigned j=2;j<=M;j++){
    unsigned p=a[j]?a[j]:j,k=a[j/p];a[j]=(k%p==0)?k/p:k*p;
  }
  std::vector<E> records;records.reserve(N);
  for(unsigned x=1;x<=N;x++){
    unsigned u=a[x],v=a[x+1],w=a[8*x+1],g=std::gcd(u,v);
    std::uint64_t uv=std::uint64_t(u/g)*(v/g),h=std::gcd(uv,std::uint64_t(w));
    unsigned __int128 d=static_cast<unsigned __int128>(uv/h)*(w/h);
    records.push_back({std::uint64_t(d),unsigned(d>>64),x});
  }
  std::sort(records.begin(),records.end(),[](E x,E y){return x.hi!=y.hi?x.hi<y.hi:x.lo!=y.lo?x.lo<y.lo:x.id<y.id;});
  for(unsigned i=0;i<N;){
    unsigned j=i+1;while(j<N&&records[i].hi==records[j].hi&&records[i].lo==records[j].lo)++j;
    if(j>i+1){std::cout<<records[i].hi<<" "<<records[i].lo;
      for(unsigned t=i;t<j;t++)std::cout<<" "<<records[t].id;
      std::cout<<"\n";}
    i=j;
  }
}
