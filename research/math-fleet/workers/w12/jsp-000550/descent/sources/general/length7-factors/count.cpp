#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>
using i64=std::int64_t;

// Enumerate successive powers of T in the polynomial power basis,
// recording both the logarithm and its inverse. Full-cycle checks also
// certify that each input defines the asserted finite field.
int main(){
  int p,e;
  while(std::cin>>p>>e){
    std::vector<int> f(e);
    int q=1;
    for(int &v:f){std::cin>>v;q*=p;}
    int h=q-1;
    std::vector<int> log(q,-1),exp(h);
    int u=1;
    for(int k=0;k<h;k++){
      if(log[u]!=-1||u==0)throw std::runtime_error("invalid power cycle");
      log[u]=k;exp[k]=u;
      int lead=u/(q/p), rem=u, v=0,prev=0,m=1;
      for(int j=0;j<e;j++){
        int d=(prev-lead*f[j])%p;if(d<0)d+=p;
        v+=d*m;m*=p;prev=rem%p;rem/=p;
      }
      u=v;
    }
    if(u!=1)throw std::runtime_error("incomplete cycle");
    std::vector<i64> sums(p,0);
    for(int twist=0;twist<=1;twist++){
      // twist=1 scales x² by the primitive (and hence nonsquare) generator.
      std::vector<unsigned char> hist(h,0);
      i64 zeros=1;
      for(int k=0;k<h;k++){
        int v=exp[(2*k+twist)%h], const_term=v%p;
        int l1=log[v-1+(const_term<1?p:0)];
        int l4=log[v-4+(const_term<4?p:0)];
        int l9=log[v-9+(const_term<9?p:0)];
        if(l1<0||l4<0||l9<0){zeros++;continue;}
        int image=(k+l1+l4+l9)%h;
        if(++hist[image]>7)throw std::runtime_error("degree bound");
      }
      i64 checksum=zeros;
      for(auto v:hist)checksum+=v;
      if(checksum!=q)throw std::runtime_error("incomplete histogram");
      for(int r=1;r<p;r++){
        auto& s=sums[r];s+=zeros*zeros;
        int j=log[r];
        for(int i=0;i<h;i++){s+=(int)hist[i]*(int)hist[j];if(++j==h)j=0;}
        int k=std::gcd(7,h);
        if(log[r]%k==0)s+=k; // the points at infinity satisfy l^7=r
      }
    }
    for(int r=1;r<p;r++){
      if(sums[r]%2)throw std::runtime_error("nonintegral quotient count");
      std::cout<<p<<" "<<e<<" "<<r<<" "<<sums[r]/2<<"\n";
    }
  }
}
