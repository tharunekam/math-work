// Evaluate each bivariate Hurwitz minor at a signed-base Kronecker point,
// then recover and inspect every allowed coefficient exactly.
#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

int main() {
    unsigned degree, side, width;
    if (!(std::cin>>degree>>side>>width) || width%64!=0) return 2;
    const size_t stride=degree*side+1, slots=stride*stride, limbs=width/64;
    std::vector<mpz_class> coef(degree+1), divs{1};
    for(unsigned j=0;j<=degree;++j)for(unsigned a=0;a<=side;++a)for(unsigned b=0;b<=side;++b) {
        mpz_class c;
        if(!(std::cin>>c))return 3;
        mpz_mul_2exp(c.get_mpz_t(),c.get_mpz_t(),width*(a+stride*b));
        coef[j]+=c;
    }
    auto inspect = [&](unsigned order, const mpz_class &p) {
        unsigned bound = side*std::max(order,1u);
        mpz_class bits;
        mpz_fdiv_r_2exp(bits.get_mpz_t(),p.get_mpz_t(),width*slots);
        std::vector<uint64_t> v(slots*limbs);
        size_t words;
        mpz_export(v.data(),&words,-1,sizeof(uint64_t),0,0,bits.get_mpz_t());
        bool carry=false, initialized=false;
        unsigned pos=0, neg=0, zero=0, stray=0;
        mpz_class min, min_nonconstant, origin, digit, base=1;
        bool init_nc=false;
        base<<=width;
        for(size_t i=0;i<slots;++i) {
            mpz_import(digit.get_mpz_t(),limbs,-1,sizeof(uint64_t),0,0,&v[i*limbs]);
            if(carry)digit+=1;
            carry=(digit>=base/2);
            if(carry)digit-=base;
            unsigned a=i%stride,b=i/stride;
            if(a>bound || b>bound) {if(digit!=0) ++stray;continue;}
            if(!initialized || digit<min)min=digit;
            initialized=true;
            if(i && (!init_nc || digit<min_nonconstant)) {min_nonconstant=digit;init_nc=true;}
            if(!i) origin=digit;
            if(digit>0)++pos; else if(digit==0)++zero; else ++neg;
        }
        if(stray || ((!carry)!=(p>=0))) {
            std::cerr<<"digit extent failure at "<<order<<"\n";exit(4);
        }
        std::cout<<order<<" "<<pos<<" "<<zero<<" "<<neg<<" "<<min<<" "
                 <<min_nonconstant<<" "<<origin<<"\n"<<std::flush;
    };
    inspect(0,coef[0]);
    std::vector<mpz_class> up,lo;
    for(unsigned j=0;j<=degree;++j)
        (j%2?lo:up).push_back(coef[j]);
    divs.push_back(lo[0]);inspect(1,lo[0]);
    for(unsigned t=2;t<=degree;++t) {
        size_t n=std::max(up.size(),lo.size());
        up.resize(n);lo.resize(n);
        std::vector<mpz_class> next;
        for(size_t j=1;j<n;++j){
            mpz_class numerator=lo[0]*up[j]-up[0]*lo[j];
            mpz_class denominator=t>=3?divs[t-3]:mpz_class(1);
            if(denominator==0 || !mpz_divisible_p(numerator.get_mpz_t(),denominator.get_mpz_t()))return 5;
            mpz_divexact(numerator.get_mpz_t(),numerator.get_mpz_t(),denominator.get_mpz_t());
            next.push_back(std::move(numerator));
        }
        up=std::move(lo);lo=std::move(next);
        divs.push_back(lo[0]); inspect(t,lo[0]);
    }
}
