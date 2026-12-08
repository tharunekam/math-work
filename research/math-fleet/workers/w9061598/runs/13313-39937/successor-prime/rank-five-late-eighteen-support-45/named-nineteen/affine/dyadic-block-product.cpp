#include <gmpxx.h>
#include <algorithm>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <iterator>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = mpz_class;
using Vector = std::vector<Integer>;
using U64 = uint64_t;

static Integer from64(U64 x) {
  Integer result;
  mpz_import(result.get_mpz_t(), 1, 1, sizeof(x), 0, 0, &x);
  return result;
}

static const Integer modulus =
  ((Integer(1) << 3328) + 1) /
  (((Integer(1) << 256) + 1) * 13313 * 39937);

static Integer reduce(const Integer& x) {
  Integer out;
  mpz_mod(out.get_mpz_t(), x.get_mpz_t(), modulus.get_mpz_t());
  return out;
}

static Integer inverse(const Integer& x) {
  Integer out;
  if (!mpz_invert(out.get_mpz_t(), x.get_mpz_t(), modulus.get_mpz_t())) {
    Integer common;
    mpz_gcd(common.get_mpz_t(), x.get_mpz_t(), modulus.get_mpz_t());
    throw std::runtime_error("interpolation denominator has gcd " + common.get_str());
  }
  return out;
}

static Vector simultaneous_inverses(const Vector& values) {
  Vector result(values.size());
  Integer product = 1;
  for (size_t i=0;i<values.size();++i) {
    result[i]=product;
    product=reduce(product*values[i]);
  }
  Integer suffix=inverse(product);
  for (size_t i=values.size();i-- > 0;) {
    Integer old=suffix;
    suffix=reduce(suffix*values[i]);
    result[i]=reduce(result[i]*old);
  }
  return result;
}

static Integer pack(const Vector& values, size_t stride) {
  if (values.empty()) return 0;
  Integer result;
  const size_t size=values.size()*stride;
  mp_limb_t* raw=mpz_limbs_write(result.get_mpz_t(),size);
  std::fill(raw,raw+size,0);
  for (size_t i=0;i<values.size();++i) {
    const size_t n=mpz_size(values[i].get_mpz_t());
    if(n>stride||values[i]<0) throw std::logic_error("unexpected coefficient");
    if(n) std::copy_n(mpz_limbs_read(values[i].get_mpz_t()),n,raw+i*stride);
  }
  size_t used=size;
  while(used&&raw[used-1]==0)--used;
  mpz_limbs_finish(result.get_mpz_t(),used);
  return result;
}

class Interpolator {
  size_t degree, stride;
  Integer packed_weights;
 public:
  explicit Interpolator(const Vector& y) : degree(y.size()-1) {
    const auto bits=mpz_sizeinbase(modulus.get_mpz_t(),2);
    // Fewer than 2^32 signed-free coefficients can contribute to a slot.
    stride=(2*bits+32+GMP_NUMB_BITS-1)/GMP_NUMB_BITS;
    if(y.size()>=(U64(1)<<32))throw std::overflow_error("degree");
    Vector factorial(y.size(),Integer(1));
    for(size_t i=1;i<=degree;++i)factorial[i]=reduce(factorial[i-1]*from64(i));
    Vector inv=simultaneous_inverses(factorial);
    Vector weights(y.size());
    for(size_t i=0;i<=degree;++i){
      weights[i]=reduce(y[i]*inv[i]*inv[degree-i]);
      if((degree-i)%2)weights[i]=reduce(-weights[i]);
    }
    packed_weights=pack(weights,stride);
  }

  Vector shift(const Integer& at,size_t length)const {
    if(!length)return {};
    Vector den(degree+length);
    Integer first=reduce(at-from64(degree));
    for(size_t i=0;i<den.size();++i){den[i]=first;if(++first==modulus)first=0;}
    Vector inv=simultaneous_inverses(den);
    Integer b=pack(inv,stride),c=packed_weights*b;
    b=0;
    const size_t nc=mpz_size(c.get_mpz_t());
    const mp_limb_t* ptr=mpz_limbs_read(c.get_mpz_t());
    Vector out(length);
    Integer falling=1;
    for(size_t i=0;i<=degree;++i)falling=reduce(falling*den[i]);
    for(size_t j=0;j<length;++j){
      size_t off=(degree+j)*stride;
      if(off<nc)mpz_import(out[j].get_mpz_t(),std::min(stride,nc-off),-1,
                            sizeof(mp_limb_t),0,GMP_NAIL_BITS,ptr+off);
      out[j]=reduce(out[j]*falling);
      if(j+1<length)falling=reduce(falling*den[degree+j+1]*inv[j]);
    }
    return out;
  }
};

static Integer progression(const Integer& a,const Integer& step,U64 count,size_t block,
                           bool emit=false,U64 firstK=0,U64 kstep=1) {
  if(block<2||(block&(block-1)))throw std::invalid_argument("power-of-two block needed");
  const U64 blocks=count/block;
  const size_t tail=count%block;
  Integer total=1,where=reduce(a);
  if(blocks){
    const Integer D=from64(block),invd=inverse(D);
    Vector y={reduce(a),reduce(a+step*D)};
    for(size_t d=1;d<block;d*=2){
      Interpolator interp(y);
      Vector extra=interp.shift(from64(d+1),d);
      y.insert(y.end(),std::make_move_iterator(extra.begin()),std::make_move_iterator(extra.end()));
      Vector second=interp.shift(reduce(from64(d)*invd),2*d+1);
      for(size_t i=0;i<y.size();++i)y[i]=reduce(y[i]*second[i]);
    }
    const Interpolator full(y);
    U64 done=0;
    auto consume=[&](const Vector& terms,size_t length){
      Integer local=1;
      for(size_t j=0;j<length;++j)local=reduce(local*terms[j]);
      total=reduce(total*local);
      if(emit){
        Integer common;
        mpz_gcd(common.get_mpz_t(),local.get_mpz_t(),modulus.get_mpz_t());
        const U64 n=U64(length)*block;
        std::cout<<"BLOCK "<<(firstK+done*block*kstep)<<" "<<n<<" "<<kstep<<" "
                 <<local<<" "<<common<<std::endl;
        if(common!=1)throw std::runtime_error("nontrivial block gcd "+common.get_str());
      }
      done+=length;
    };
    consume(y,size_t(std::min<U64>(blocks,y.size())));
    while(done<blocks){
      const size_t n=size_t(std::min<U64>(block,blocks-done));
      Vector next=full.shift(from64(done),n);
      consume(next,n);
    }
    where=reduce(a+step*from64(count-tail));
  }
  Integer tailprod=1;
  for(size_t i=0;i<tail;++i){tailprod=reduce(tailprod*where);where=reduce(where+step);}
  if(emit&&tail){
    Integer common;
    mpz_gcd(common.get_mpz_t(),tailprod.get_mpz_t(),modulus.get_mpz_t());
    std::cout<<"BLOCK "<<(firstK+(count-tail)*kstep)<<" "<<tail<<" "<<kstep<<" "
             <<tailprod<<" "<<common<<std::endl;
    if(common!=1)throw std::runtime_error("nontrivial tail gcd "+common.get_str());
  }
  return reduce(total*tailprod);
}

int main(int argc,char**argv){
  try{
    if(argc!=5&&argc!=6)throw std::runtime_error("first-k count k-step block [control]");
    const U64 first=std::stoull(argv[1]),n=std::stoull(argv[2]),ks=std::stoull(argv[3]);
    const size_t block=std::stoul(argv[4]);const bool control=argc==6;
    if(n==0||ks==0||n-1>((std::numeric_limits<U64>::max)()-first)/ks)
      throw std::runtime_error("invalid range");
    const Integer a=13313+39936*from64(first),step=39936*from64(ks);
    if(control&&n>2000000)throw std::runtime_error("direct control too large");
    Integer result=progression(a,step,n,block,!control,first,ks),g;
    mpz_gcd(g.get_mpz_t(),result.get_mpz_t(),modulus.get_mpz_t());
    if(control){
      Integer direct=1,x=reduce(a);
      for(U64 i=0;i<n;++i){direct=reduce(direct*x);x=reduce(x+step);}
      if(result!=direct)throw std::logic_error("direct comparison failed");
    }
    std::cout<<"FINAL "<<first<<" "<<n<<" "<<ks<<" "<<block<<" "<<result<<" "<<g<<std::endl;
    return g==1?0:3;
  }catch(const std::exception&e){std::cerr<<e.what()<<std::endl;return 2;}
}
