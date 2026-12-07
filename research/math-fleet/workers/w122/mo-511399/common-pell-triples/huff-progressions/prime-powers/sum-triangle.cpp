#include <algorithm>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <utility>
#include <vector>
using I=long long;
using Wide=__int128_t;
I inverse(I a,I p){
  I r=p,s=a,x=0,y=1;
  while(s){I q=r/s;I v=r-q*s;r=s;s=v;v=x-q*y;x=y;y=v;}
  assert(r==1);return (x%p+p)%p;
}
I squareRoot(I n){I v=std::sqrt((long double)n);while((v+1)*(v+1)<=n)++v;while(v*v>n)--v;return v;}
int main(int argc,char**argv){
  int upper=std::stoi(argv[1]);assert(upper>=3&&upper<=30000);
  int first=argc>2?std::stoi(argv[2]):3;
  std::vector<int> primes;for(int n=2;n<=upper;n++){bool yes=true;for(auto p:primes){if(p*p>n)break;if(n%p==0){yes=false;break;}}if(yes)primes.push_back(n);}
  I pairs=0,crtTests=0,models=0,marks=0,twos=0,threes=0,maxN=0;
  for(int c=first;c<=upper;c++){
    std::vector<int> residual(c);std::vector<std::vector<int>> factors(c);
    for(int x=1;x<c;x++)residual[x]=1+c*x;
    for(int p:primes){if(p>c)break;if(c%p==0)continue;
      int start=p-inverse(c%p,p);
      for(int x=start;x<c;x+=p){bool odd=false;while(residual[x]%p==0){residual[x]/=p;odd=!odd;}if(odd)factors[x].push_back(p);}
    }
    std::map<int,std::vector<std::pair<int,I>>> found;
    for(int x=1;x<c;x++){
      pairs++;if(residual[x]>1)factors[x].push_back(residual[x]);
      const I L=1+I(c)*x,half=(c-1)/2;
      I M=1;std::vector<I> rr{0};
      for(I p:factors[x]){
        I im=inverse(M%p,p);std::vector<I> next;
        for(I v:rr)for(I tgt:{I(0),I(c)%p}){
          I j=(((tgt-v)%p+p)%p)*im%p,z=v+M*j;
          if(z<=half)next.push_back(z);
        }
        rr.swap(next);M*=p;
      }
      for(I v:rr)for(I a=v?v:M;a<=half;a+=M){
        if(std::gcd(a,I(c))!=1)continue;
        I b=c-a,z=L+a*b*x*x;assert(z%M==0);crtTests++;
        I q=squareRoot(z/M);
        if(q*q!=z/M)continue;
        I vL=squareRoot(L/M),y=M*vL*q;assert(vL*vL*M==L);
        assert(Wide(y)*y==Wide(1+a*x)*(1+b*x)*L);
        found[a].push_back({x,y});marks++;
      }
    }
    for(auto&[a,v]:found){models++;maxN=std::max(maxN,I(v.size()));
      if(v.size()<2)continue;twos++;if(v.size()>=3)threes++;
      std::cout<<a<<' '<<c-a;for(auto[x,y]:v)std::cout<<' '<<x<<':'<<y;std::cout<<'\n';
    }
  }
  std::cerr<<"c "<<first<<" "<<upper<<" cx "<<pairs<<" CRT "<<crtTests<<" models "<<models<<" marks "<<marks<<" atLeast2 "<<twos<<" atLeast3 "<<threes<<" max "<<maxN<<'\n';
}
