#include <gmpxx.h>
#include "../frobenian-support/prime-support.hpp"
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
  U ratios=0, convergents=0, odd=0, tested=0, retries=0, hits=0, passed64=0, localRejected=0;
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
  const U c64=C.get_ui(),n64=absolute(target).get_ui();
  if(cube(integer_cube_root(C))==C)throw std::runtime_error("unexpected rational cube root");
  mp_bitcnt_t bits=2*mpz_sizeinbase(bound.get_mpz_t(),2)+40;
  for(;;bits*=2) {
    const Z denominator=Z(1)<<bits;
    const Z radicand=C<<(3*bits);
    const Z lower=integer_cube_root(radicand);
    if(cube(lower)>=radicand||cube(lower+1)<=radicand)throw std::runtime_error("root bracket");
    Z x=lower,y=denominator;
    Z b0=1,b1=0,q,r,B;
    U a0=0,a1=1;
    std::vector<Solution> found;
    U convergents=0,oddPairs=0,tested=0,passed64=0;
    while(y!=0) {
      mpz_fdiv_qr(q.get_mpz_t(),r.get_mpz_t(),x.get_mpz_t(),y.get_mpz_t());
      const U a=q.get_ui()*a1+a0;
      B=q*b1+b0;
      if(B>bound) {
        // The right boundary of the final continued-fraction cylinder is A/B
        // at odd index, and (A+a_prev)/(B+b_prev) at even index. The lower
        // dyadic endpoint follows this path. Certify the upper endpoint once.
        const bool oddIndex=(convergents&1)!=0;
        if(oddIndex ? r<=B : y-r<=B+b1)break;
        total.ratios++;total.convergents+=convergents;total.odd+=oddPairs;total.tested+=tested;
        total.passed64+=passed64;total.hits+=found.size();
        for(const auto& w:found) {
          std::cout<<"witness u="<<w.u<<" v="<<w.v<<" h="<<w.h<<" A="<<w.a<<" B="<<w.b
                   <<" odd="<<w.x<<","<<w.y<<","<<w.z<<" arguments="
                   <<(w.x-1)/2<<","<<(w.y-1)/2<<","<<(w.z-1)/2<<'\n';
        }
        return;
      }
      convergents++;
      if((a&1)&&odd(B)) {
        oddPairs++;
        const U b=B.get_ui();
        const U d64=c64*b*b*b-a*a*a,e64=a-b*(u+v);
        for(const Z& h:divisors) {
          tested++;
          const U k=h.get_ui(),z64=k*(k*k*d64+e64);
          if(z64!=n64&&z64!=U(0)-n64)continue;
          passed64++;
          // D*A-L*B equals r at odd index and -r at even index. Reconstruct
          // the full numerator only for a modular match. The increment above
          // makes an even convergent count correspond to an odd index.
          Z adjusted=lower*B;
          if((convergents&1)==0)adjusted+=r;else adjusted-=r;
          if(!mpz_divisible_2exp_p(adjusted.get_mpz_t(),bits))throw std::runtime_error("numerator identity");
          const Z A=adjusted>>bits;
          if(A.get_ui()!=a)throw std::runtime_error("numerator residue");
          const Z d=C*cube(B)-cube(A),e=A-B*(u+v),delta=h*(h*h*d+e);
          if(delta!=target&&delta!=-target)continue;
          const Z sign=delta==target?1:-1,xx=sign*h*B*u,yy=sign*h*B*v,zz=-sign*h*A;
          if(cube(xx)+cube(yy)+cube(zz)-xx-yy-zz!=target)throw std::runtime_error("witness verification failed");
          found.push_back({u,v,h,A,B,xx,yy,zz});
        }
      }
      a0=a1;a1=a;b0.swap(b1);b1.swap(B);
      x.swap(y);y.swap(r);
    }
    total.retries++;
  }
}

int main(int argc,char** argv) {
  static_assert(sizeof(unsigned long)==8,"64-bit GMP limb interface required");
  const bool full=argc>1&&std::string(argv[argc-1])=="--full-sieve";
  const bool sieve=full||(argc>1&&std::string(argv[argc-1])=="--sieve");
  if(sieve)--argc;
  if(argc!=5&&argc!=6){std::cerr<<"usage: ratio-cf N FIRST_V LAST_V MAX_DENOMINATOR [FIXED_U] [--sieve|--full-sieve]\n";return 2;}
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
  const unsigned long modLimit=std::min(2*last,8192UL);
  const unsigned long tableLimit=full ? last+(fixed?std::min(fixed,last):last) : (2*last<=10000000UL?2*last:modLimit);
  if(full&&tableLimit>10000000UL){std::cerr<<"full sieve maximum sum is 10,000,000\n";return 2;}
  std::vector<unsigned char> allowed=full?support::table(tableLimit,target):std::vector<unsigned char>(sieve?tableLimit+1:1,1);
  std::vector<unsigned long> obstructions;
  if(sieve&&!full)for(unsigned long m=2;m<=modLimit;m++) {
    if(!allowed[m])continue;
    const auto goal=mpz_fdiv_ui(target.get_mpz_t(),m);
    bool soluble=false;
    for(unsigned long r=0;r<m;r++)if(((r*r%m)*r+m-r)%m==goal){soluble=true;break;}
    if(soluble)continue;
    obstructions.push_back(m);
    for(auto s=m;s<=tableLimit;s+=m)allowed[s]=0;
  }
  Counts total;
  auto inspect=[&](unsigned long u,unsigned long v) {
    const auto s=u+v;
    if(sieve&&(s<=tableLimit ? !allowed[s] : std::any_of(obstructions.begin(),obstructions.end(),
                  [&](auto m){return s%m==0;}))){total.localRejected++;return;}
    ratio(u,v,target,bound,divisors,total);
  };
  for(auto v=first;v<=last;v++)if(v%2){
    if(fixed){if(fixed<=v&&std::gcd(fixed,v)==1)inspect(fixed,v);}
    else for(auto u=1UL;u<=v;u+=2)if(std::gcd(u,v)==1)inspect(u,v);
  }
  std::cout<<"n="<<n<<" firstV="<<first<<" lastV="<<last<<" maxDen="<<bound
           <<" fixedU="<<fixed<<" ratios="<<total.ratios<<" convergents="<<total.convergents
           <<" bothOdd="<<total.odd<<" testedScales="<<total.tested<<" precisionDoublings="<<total.retries
           <<" localRejected="<<total.localRejected<<" passed64="<<total.passed64<<" witnesses="<<total.hits<<"\n";
}
