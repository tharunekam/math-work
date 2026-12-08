#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using I=__int128_t; using U=uint64_t;
int main(int argc,char**argv){
 int K=argc>1?stoi(argv[1]):100000; assert(K>=7 && K<=1000000);
 vector<int> spf(K+1);for(int p=2;p<=K;++p)if(!spf[p])for(int q=p;q<=K;q+=p)if(!spf[q])spf[q]=p;
 U divisors=0, candidate=0, primitive=0, domain=0, integral=0, roots=0;
 for(U k=7;k<=(U)K;++k){
  U C=k*(k-1),h=(k-1)*(k-1),d=k*h,j0=d-C-1;
  vector<U> ds{1};
  auto extend=[&](U x,int mult){while(x>1){U p=spf[x];int e=0;while(x%p==0){x/=p;++e;}size_t s=ds.size();U pp=1;for(int i=1;i<=mult*e;++i){pp*=p;for(size_t z=0;z<s;++z)ds.push_back(ds[z]*pp);}}};
  extend(k,1);extend(k-1,2);
  for(U a:ds){++divisors;assert(d%a==0); U step=d/a,N=max(a,k+1); U low=j0/step+(j0%step!=0),hi=j0/step+5;
   for(U b=low;b<=hi;++b){++candidate;if(gcd(a,b)!=1)continue;++primitive;
    I j=I(step)*b, A=I(d)*(j-h), B=2*A-j*C,D=j*j-A;
    if(j*I(k+1)>I(d)*(k+2)||D<=0||D>(B+A/N)/N)continue;
    ++domain;assert(A>0 && B>A);
    I n=B/D+1;if(n<N||n%a)continue;++integral;
    if(A%n==0 && D*n==B+A/n){++roots;cout<<"ROOT k="<<k<<" a="<<a<<" b="<<b<<endl;}
   }
  }
  if(k==500||k==1000||k==10000||k==100000||k==(U)K)cout<<"k="<<k<<" divisors="<<divisors<<" tested="<<candidate<<" primitive="<<primitive<<" domain="<<domain<<" integer_candidates="<<integral<<" roots="<<roots<<endl;
 }
 return roots?1:0;
}
