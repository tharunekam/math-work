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
 auto divisors=[&](U x){vector<U> ds{1};while(x>1){U p=spf[x],pp=1;size_t s=ds.size();while(x%p==0){x/=p;pp*=p;for(size_t i=0;i<s;++i)ds.push_back(ds[i]*pp);}}return ds;};
 U pairs=0, primitive=0, positive=0, roots=0;
 for(U k=7;k<=(U)K;++k){
  U C=k*(k-1);auto dk=divisors(k),dm=divisors(k-1);
  for(U x:dk)for(U y:dm){U a=x*y;assert(C%a==0);
   U hi=a/(k-1),lo=hi>5?hi-5:1;if(a==1)lo=hi=0;
   for(U c=lo;c<=hi;++c){++pairs;U b=a-c;if(gcd(a,b)!=1)continue;++primitive;
    I q=I(a)*a-I(k)*b*c;if(q<=0)continue;
    I L=I(k-1)*q,P=I(k)*(2*k-3)*b-I(2)*(k-1)*a,R=I(C/a)*b-(k-1);
    if(R<=0||P<=0)continue;++positive;
    I l=0,r=(P+R)/L+1;
    while(r-l>1){I z=(l+r)/2;if(L*z<=P+R/z)l=z;else r=z;}
    if(l>0&&R%l==0&&L*l==P+R/l&&I(a)*l>=k+1){++roots;cout<<"ROOT k="<<k<<" a="<<a<<" c="<<c<<endl;}
   }
  }
  if(k==500||k==1000||k==10000||k==100000||k==(U)K)cout<<"k="<<k<<" pairs="<<pairs<<" primitive="<<primitive<<" positive="<<positive<<" roots="<<roots<<endl;
 }
 return roots?1:0;
}
