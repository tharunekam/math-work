#pragma once
#include <array>
#include <cstdint>
#include <stdexcept>
#include <vector>

namespace support {
using Word = std::uint64_t;
using Poly = std::array<Word,3>;

inline Poly multiply(Poly left, Poly right, Word p, Word n) {
  const auto [a,b,c]=left;
  const auto [d,e,f]=right;
  const Word s3=(b*f+c*e)%p, s4=c*f%p;
  return {(a*d+s3*n)%p,(a*e+b*d+s3+s4*n)%p,(a*f+b*e+c*d+s4)%p};
}

inline bool has_root(Word p, Word n) {
  Poly r{1,0,0}, base{0,1,0};
  for (Word exponent=p; exponent; exponent/=2) {
    if(exponent%2)r=multiply(r,base,p,n);
    if(exponent>1)base=multiply(base,base,p,n);
  }
  const Word c=r[0], b=(r[1]+p-1)%p, a=r[2];
  const Word an=a*n%p,bn=b*n%p,d=(c+a)%p,e=(an+b)%p;
  const Word k0=(d*d+p*p-e*b)%p,k1=(b*d+p*p-e*a)%p,k2=(b*b+p*p-d*a)%p;
  return (c*k0+p*p-an*k1+bn*k2)%p==0;
}

template<class Target>
std::vector<unsigned char> table(Word last, const Target& target) {
  if(last>10000000)throw std::range_error("full prime support table exceeds 10,000,000");
  std::vector<unsigned char> prime(last+1,1),allowed(last+1,1);
  for(Word p=2;p*p<=last;p++)if(prime[p])
    for(Word j=p*p;j<=last;j+=p)prime[j]=0;
  for(Word p=2;p<=last;p++)if(prime[p]&&!has_root(p,mpz_fdiv_ui(target.get_mpz_t(),p)))
    for(Word j=p;j<=last;j+=p)allowed[j]=0;
  return allowed;
}
} // namespace support
