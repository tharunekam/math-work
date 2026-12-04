#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <cmath>
#include <iostream>
#include <numeric>
#include <set>
#include <sstream>
#include <vector>

using I=__int128_t;
using U=__uint128_t;
using L=long long;
using Z=mpz_class;

static std::string dec(I n) {
 if(n<0)return "-"+dec(-n);
 std::string s;
 do{s.push_back(char('0'+int(n%10)));n/=10;}while(n);
 std::reverse(s.begin(),s.end());return s;
}
static I isqrt(I n){
 I r=(I)std::sqrt((long double)n);
 while((r+1)*(r+1)<=n)++r;
 while(r*r>n)--r;
 return r;
}
static bool pair_roots(I t,I u,I h,L p,std::array<I,2>&out){
 I S=t+h-u;
 if(S<2)return false;
 I N=t*h*h+8*h/p;
 if(N<=0 || N%(4*u))return false;
 I P=N/(4*u),D=S*S-4*P;
 if(D<0)return false;
 I w=isqrt(D);
 if(w*w!=D || (S-w)%2)return false;
 out={(S-w)/2,(S+w)/2};
 return out[0]>0;
}
int main(int argc,char**argv){
 if(argc!=2)return 2;
 L maxu=std::stoll(argv[1]);
 if(maxu<1||maxu>10000000)return 2;
 long long basepairs=0,tries=0,tinteger=0,firsts=0,both=0;
 for(L d:{1,2,4,8}){
  std::vector<std::pair<L,L>> coeff;
  for(L a=1;a*a<8*d;a++)for(L b=a+1;a*b<=8*d;b++)if((8*d)%(a*b)==0)coeff.emplace_back(a,b);
  for(L m=1;d*m*(m+1)<=2*maxu;m++){
   L end=2*maxu/(d*m);
   for(L n=m+1;n<=end;n++){
    if((d*m*n)%2 || std::gcd(m,n)!=1)continue;
    ++basepairs;
    I u=(I)d*m*n/2;
    for(int sign:{1,-1}){
     I k=n+sign*m,h=sign*(I)d*m*m,j=sign*(I)d*n*n;
     I denom=(I)d*k*k;
     for(auto [a,b]:coeff){
      ++tries;I p=a*b,num=8*(a*u+1)*(b*u+1),dd=p*denom;
      if(num%dd)continue;
      I t=u-sign*num/dd;
      // Distinct nonzero section parameters and positive regular input.
      if(t<=0||t==u)continue;
      ++tinteger;std::array<I,2> r,s;
      if(!pair_roots(t,u,h,p,r))continue;
      ++firsts;
      if(firsts<=20)std::cout<<"FIRST "<<a<<" "<<b<<" "<<dec(a+b+p*t)<<" u "<<dec(u)<<" t "<<dec(t)<<" h "<<dec(h)<<" companions "<<dec(r[0])<<" "<<dec(r[1])<<std::endl;
      if(!pair_roots(t,u,j,p,s))continue;
      ++both;
      I c=a+b+p*t;std::set<I> xs{t,u,r[0],r[1],s[0],s[1]};
      std::cout<<"SPLIT "<<a<<" "<<b<<" "<<dec(c)<<" shared "<<dec(u)<<" h "<<dec(h)<<" j "<<dec(j)<<" count "<<xs.size()<<" x";
      Z C(dec(c));for(I x:xs){Z X(dec(x));Z sq=(static_cast<long>(a)*X+1)*(static_cast<long>(b)*X+1)*(C*X+1);if(!mpz_perfect_square_p(sq.get_mpz_t()))throw std::runtime_error("cubic did not square");std::cout<<" "<<dec(x);}
      std::cout<<std::endl;
     }
    }
   }
  }
 }
 std::cout<<"BOUND "<<maxu<<" reduced_pairs "<<basepairs<<" signed_coefficient_cases "<<tries<<" integer_t "<<tinteger<<" first_positive_splits "<<firsts<<" double_positive_splits "<<both<<std::endl;
}
