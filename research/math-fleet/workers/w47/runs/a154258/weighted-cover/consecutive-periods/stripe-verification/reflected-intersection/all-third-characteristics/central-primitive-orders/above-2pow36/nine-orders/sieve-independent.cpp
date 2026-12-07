#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>
using U=std::uint64_t;using V=__uint128_t;
struct Montgomery{
 U p,one,inv;
 explicit Montgomery(U m):p(m),one((V(1)<<64)%m),inv(1){for(int i=0;i<6;i++)inv*=2-p*inv;inv=0-inv;}
 U add(U x,U y)const{U r=x+y;return r>=p?r-p:r;}
 U mul(U x,U y)const{V z=V(x)*y;U v=U((z+V(U(z)*inv)*p)>>64);return v>=p?v-p:v;}
 bool returns(U n)const{U a=0,b=one;
  for(int j=63-__builtin_clzll(n);j>=0;--j){U b2=add(b,b);U c=mul(a,b2>=a?b2-a:b2+p-a),f=add(mul(a,a),mul(b,b));if(n>>j&1){a=f;b=add(c,f);}else{a=c;b=f;}}
  return a==0&&b==one;
 }
};
U invmod(U x,U q){U r=1,a=x%q,n=q-2;for(;n;n>>=1,a=a*a%q)if(n&1)r=r*a%q;return r;}
int main(int argc,char** argv){if(argc<4)return 2;U lower=U(1)<<std::atoi(argv[1]),upper=U(1)<<std::atoi(argv[2]);if(lower<(U(1)<<24)||upper>(U(1)<<44)||upper<=lower)return 3;U root=1;while((root+1)*(root+1)<=upper)++root;std::vector<unsigned char> primes(root+1,1);primes[0]=primes[1]=0;for(U q=2;q*q<=root;q++)if(primes[q])for(U a=q*q;a<=root;a+=q)primes[a]=0;
 for(int arg=3;arg<argc;arg++){U T=std::strtoull(argv[arg],nullptr,10),candidates=0,primeCount=0,full=0,exact=0;
  if(T%12!=0)return 4;
  std::vector<U> factors;U t=T;for(U q=2;q*q<=t;q++)if(t%q==0){factors.push_back(q);while(t%q==0)t/=q;}if(t>1)factors.push_back(t);
  for(U r:{U(1),T/2-1}){std::vector<std::pair<U,U>> starts;for(U q=2;q<=root;q++)if(primes[q]&&T%q)starts.push_back({q,(q-r%q)*invmod(T,q)%q});
   U lo=(lower-r)/T+1,hi=(upper-r)/T;const U step=U(1)<<19;std::vector<unsigned char> flags(step);
   for(U k=lo;k<=hi;k+=step){U size=std::min(step,hi-k+1);std::fill(flags.begin(),flags.begin()+size,1);for(auto [q,pos]:starts){U b=(pos+q-k%q)%q;for(;b<size;b+=q)flags[b]=0;}candidates+=size;
    for(U j=0;j<size;j++)if(flags[j]){U p=T*(k+j)+r;++primeCount;Montgomery m(p);if(!m.returns(T))continue;++full;bool prim=true;for(U q:factors)if(m.returns(T/q)){prim=false;break;}if(prim){++exact;std::cout<<"prime "<<T<<" "<<p<<std::endl;}}
   }
  }
  std::cout<<"period "<<T<<" interval "<<lower<<" "<<upper<<" candidates "<<candidates<<" primes "<<primeCount<<" full "<<full<<" exact "<<exact<<std::endl;
 }
}
