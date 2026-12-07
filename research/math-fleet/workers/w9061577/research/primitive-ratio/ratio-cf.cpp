#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Z = mpz_class;
using U = std::uint64_t;

struct Counts {
  U ratios=0, convergents=0, odd=0, tested=0, retries=0, hits=0;
};

Z cube(const Z& x) { return x*x*x; }
Z integer_cube_root(const Z& n) {
  Z r;
  mpz_root(r.get_mpz_t(),n.get_mpz_t(),3);
  return r;
}
bool odd(const Z& n) { return mpz_odd_p(n.get_mpz_t()); }
Z absolute(const Z& n) { return abs(n); }

struct Solution {
  unsigned long u,v;
  Z h,a,b,x,y,z;
};

void ratio(unsigned long u,unsigned long v,const Z& target,const Z& bound,
           const std::vector<Z>& divisors, Counts& total) {
  const Z C=cube(Z(u))+cube(Z(v));
  if(cube(integer_cube_root(C))==C)throw std::runtime_error("unexpected rational cube root");
  mp_bitcnt_t bits=2*mpz_sizeinbase(bound.get_mpz_t(),2)+40;
  for(;;bits*=2) {
    const Z denominator=Z(1)<<bits;
    const Z radicand=C<<(3*bits);
    const Z lower=integer_cube_root(radicand);
    if(cube(lower)>=radicand||cube(lower+1)<=radicand)throw std::runtime_error("root bracket");
    Z x=lower,y=denominator,X=lower+1,Y=denominator;
    Z a0=0,a1=1,b0=1,b1=0,q,Q,r,R,A,B;
    std::vector<Solution> found;
    U convergents=0,oddPairs=0,tested=0;
    while(y!=0&&Y!=0) {
      mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
      mpz_fdiv_qr(Q.get_mpz_t(),R.get_mpz_t(),X.get_mpz_t(),Y.get_mpz_t());
      if(q!=Q)break;
      A=q*a1+a0; B=q*b1+b0;
      if(B>bound) {
        total.ratios++;total.convergents+=convergents;total.odd+=oddPairs;total.tested+=tested;
        total.hits+=found.size();
        for(const auto& w:found) {
          std::cout<<"witness u="<<w.u<<" v="<<w.v<<" h="<<w.h<<" A="<<w.a<<" B="<<w.b
                   <<" odd="<<w.x<<","<<w.y<<","<<w.z<<" arguments="
                   <<(w.x-1)/2<<","<<(w.y-1)/2<<","<<(w.z-1)/2<<'\n';
        }
        return;
      }
      convergents++;
      if(odd(A)&&odd(B)) {
        oddPairs++;
        const Z d=C*cube(B)-cube(A),e=A-B*(u+v);
        for(const Z& h:divisors) {
          tested++;
          const Z delta=h*(h*h*d+e);
          if(delta!=target&&delta!=-target)continue;
          const Z sign=delta==target?1:-1,xx=sign*h*B*u,yy=sign*h*B*v,zz=-sign*h*A;
          if(cube(xx)+cube(yy)+cube(zz)-xx-yy-zz!=target)throw std::runtime_error("witness verification failed");
          found.push_back({u,v,h,A,B,xx,yy,zz});
        }
      }
      a0.swap(a1);a1.swap(A);b0.swap(b1);b1.swap(B);
      x.swap(y);y.swap(r);X.swap(Y);Y.swap(R);
    }
    total.retries++;
  }
}

int main(int argc,char** argv) {
  if(argc!=5&&argc!=6){std::cerr<<"usage: ratio-cf N FIRST_V LAST_V MAX_DENOMINATOR [FIXED_U]\n";return 2;}
  const Z n(argv[1]),target=24*n,bound(argv[4]);
  const auto first=std::stoul(argv[2]),last=std::stoul(argv[3]);
  const auto fixed=argc==6 ? std::stoul(argv[5]) : 0UL;
  if(n==0||bound<1||first<1||last<first||last>1000000000UL||(argc==6&&(!fixed||fixed%2==0)))return 2;
  Z oddPart=absolute(target);while(!odd(oddPart))oddPart/=2;
  std::vector<Z> divisors;
  for(Z d=1;d*d<=oddPart;d+=2)if(oddPart%d==0){
    divisors.push_back(d);if(d*d!=oddPart)divisors.push_back(oddPart/d);
  }
  std::sort(divisors.begin(),divisors.end());
  Counts total;
  for(auto v=first;v<=last;v++)if(v%2){
    if(fixed){if(fixed<=v&&std::gcd(fixed,v)==1)ratio(fixed,v,target,bound,divisors,total);}
    else for(auto u=1UL;u<=v;u+=2)if(std::gcd(u,v)==1)ratio(u,v,target,bound,divisors,total);
  }
  std::cout<<"n="<<n<<" firstV="<<first<<" lastV="<<last<<" maxDen="<<bound
           <<" fixedU="<<fixed<<" ratios="<<total.ratios<<" convergents="<<total.convergents
           <<" bothOdd="<<total.odd<<" testedScales="<<total.tested<<" precisionDoublings="<<total.retries
           <<" witnesses="<<total.hits<<"\n";
}
