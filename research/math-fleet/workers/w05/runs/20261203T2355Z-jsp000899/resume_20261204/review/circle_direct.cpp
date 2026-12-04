#include <algorithm>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <vector>

using I = std::int64_t;
I power(I b, I e, I p) { I a=1; while(e) { if(e&1) a=a*b%p; b=b*b%p; e/=2; } return a; }
bool prime(I p) { if(p<2)return false; for(I i=2;i*i<=p;++i)if(p%i==0)return false;return true; }
int main() {
  I q,p,w; int expected0,expected1; int rows=0;
  while(std::cin>>q>>p>>w>>expected0>>expected1) {
    const I m=2*q;
    if(!prime(p)||(p-1)%m||power(w,m,p)!=1)throw std::runtime_error("invalid split prime/root");
    for(I a=1;a<m;++a)if(m%a==0&&power(w,a,p)==1)throw std::runtime_error("root not primitive");
    std::vector<I> powers(m),trace(m);powers[0]=1;
    for(I i=1;i<m;++i)powers[i]=powers[i-1]*w%p;
    for(I i=0;i<m;++i)trace[i]=(powers[i]+powers[(m-i)%m])%p;
    for(I i=0;i<m;++i)for(I j=0;j<m;++j)
      if((trace[i]==trace[j])!=(i==j||(i+j)%m==0))throw std::runtime_error("trace injectivity failed");
    std::vector<bool> chord(p,false);
    for(I a=1;a<=q/2;++a)chord[(2-trace[2*a]+p)%p]=true;
    if(std::count(chord.begin(),chord.end(),true)!=q/2)throw std::runtime_error("chord count");
    int maxima[2]={0,0};
    for(int parity=0;parity<2;++parity) {
      std::set<I> unique;
      for(I i=parity;i<m;i+=2)unique.insert(trace[i]);
      std::vector<I> projections(unique.begin(),unique.end());
      for(I radius=2;radius<p-1;++radius) {
        I base=(1+radius*radius)%p;int count=0;
        for(I t:projections) {
          I value=(base-radius*t)%p;if(value<0)value+=p;
          count+=chord[value];
        }
        maxima[parity]=std::max(maxima[parity],count);
      }
    }
    if(maxima[0]!=expected0||maxima[1]!=expected1)throw std::runtime_error("certificate mismatch");
    std::cout<<q<<" "<<p<<" "<<w<<" "<<maxima[0]<<" "<<maxima[1]<<"\n";
    ++rows;
  }
  if(rows!=69)throw std::runtime_error("incomplete order range");
}
