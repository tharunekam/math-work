// Independent arbitrary-precision audit of the finite uniform-626 inequality.
// GMP arithmetic; q chosen by integer binary search rather than floating point.
#include <gmpxx.h>
#include <array>
#include <vector>
#include <iostream>
#include <cstdint>
#include <cassert>
#include <omp.h>
using I=mpz_class;
I power(const I& x,unsigned int n){I y;mpz_pow_ui(y.get_mpz_t(),x.get_mpz_t(),n);return y;}
int qmin(int S){
  long long cap=626LL*((S-2LL)*(S-3)/2+3);
  int lo=0,hi=100000;
  auto f=[](int q){return (4LL*q-1)*(4LL*q-2)/2+2;};
  while(hi-lo>1){int k=(hi+lo)/2;if(f(k)<cap)lo=k;else hi=k;}
  assert(f(lo)<cap&&f(lo+1)>=cap);return lo;
}
I scaled(int r,int q,const I& P,const I& Q){
  constexpr std::array<unsigned,8> C={1,7,21,35,35,21,7,1};
  std::array<I,8> h{};h[0]=1;
  std::array<I,8> coeff{};
  for(int j=1;j<=7;++j)coeff[j]=P*C[j]*power(Q,j-1);
  for(int n=1;n<=r;++n){
    I acc=0;I falling=1;
    for(int j=1;j<=7&&j<=n;++j){
      acc+=coeff[j]*((q+1)*j-n)*falling*h[(n-j)%8];
      falling*=n-j;
    }
    h[n%8]=std::move(acc);
  }
  return h[r%8];
}
I mixture(int r,int q,const I&P,const I&Q){
  I B=Q-P,w=power(B,q),sum=0;
  for(int i=0;i<=q;++i){
    if(7*i>=r){I bin;mpz_bin_uiui(bin.get_mpz_t(),7*i,r);sum+=w*bin;}
    if(i<q){I den=B*(i+1);w*=P*(q-i);assert(mpz_divisible_p(w.get_mpz_t(),den.get_mpz_t()));mpz_divexact(w.get_mpz_t(),w.get_mpz_t(),den.get_mpz_t());}
  }
  I fact;mpz_fac_ui(fact.get_mpz_t(),r);sum*=fact;
  I scale=power(Q,q-r);assert(mpz_divisible_p(sum.get_mpz_t(),scale.get_mpz_t()));
  return sum/scale;
}
int main(){
  for(int S:{58,59,60,124,256,512}){int q=qmin(S),r=(S+1)/2;I P=2187L*S,Q=14197L*(4*q-S);assert(scaled(r,q,P,Q)==mixture(r,q,P,Q));}
  std::vector<int> bounds(4096);
  #pragma omp parallel for schedule(dynamic,4)
  for(int S=58;S<4096;++S){
    int q=qmin(S),r=(S+1)/2;assert(q>=334&&q>=4*r);I P=2187L*S,Q=14197L*(4*q-S);assert(P>0&&P<Q);
    I fact,fall;mpz_fac_ui(fact.get_mpz_t(),r);
    mpz_bin_uiui(fall.get_mpz_t(),7*q,r);fall*=fact;
    I H=scaled(r,q,P,Q);
    I num=power(I(6*q+60),r)*power(H,4);
    I den=power(P,S)*fact*power(fall,4)*power(Q,4*r-S);
    assert(num<den&&num>0);
    I ceiling=(1000000*num+den-1)/den;bounds[S]=ceiling.get_si();
  }
  int maximum=0,first=0;
  for(int S=58;S<4096;++S)if(bounds[S]>maximum){maximum=bounds[S];first=S;}
  assert(maximum==64848&&first==58&&qmin(58)==347);
  std::cout<<"GMP exact finite bounds: 4038\nindependent binomial-mixture comparisons: 6\nmax ceiling millionths: "<<maximum<<" at S="<<first<<"\nfirst q="<<qmin(58)<<"\nPASS\n";
}
