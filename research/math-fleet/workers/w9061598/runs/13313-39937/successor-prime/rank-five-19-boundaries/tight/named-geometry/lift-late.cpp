#include <gmpxx.h>
#include <iostream>
#include <stdexcept>

using Z=mpz_class;

Z mod(const Z& x,const Z& n) { Z a; mpz_mod(a.get_mpz_t(),x.get_mpz_t(),n.get_mpz_t()); return a; }
Z power(Z x,unsigned e) { Z a; mpz_pow_ui(a.get_mpz_t(),x.get_mpz_t(),e); return a; }
Z scalar(const Z& t,const Z& exponent,const Z& n) {
    Z x=2,y=t;
    for(size_t i=mpz_sizeinbase(exponent.get_mpz_t(),2);i-- >0;) {
        const Z cross=mod(x*y-t,n);
        if(mpz_tstbit(exponent.get_mpz_t(),i)){ x=cross;y=mod(y*y-2,n); }
        else {y=cross;x=mod(x*x-2,n);}
    }
    return x;
}
Z quadratic(const Z& t,const Z& exponent,const Z& n) {
    Z a=0,b=1;
    for(size_t i=mpz_sizeinbase(exponent.get_mpz_t(),2);i-- >0;) {
        const Z aa=mod(a*a,n),ab=mod(a*b,n),bb=mod(b*b,n);
        const Z c=mod(t*aa+2*ab,n),d=mod(bb-aa,n);
        if(mpz_tstbit(exponent.get_mpz_t(),i)){a=mod(t*c+d,n);b=-c;}
        else {a=c;b=d;}
    }
    return mod(t*a+2*b,n);
}
int main() {
    Z n,t,growth; unsigned int degree;
    while (std::cin >> n >> t >> growth >> degree) {
        const Z e=power(growth,degree);
        const Z first=scalar(t,e,n),second=quadratic(t,e,n);
        if(first!=second) throw std::runtime_error("independent Lucas recurrences disagree");
        const Z difference=first-2;
        Z gcd;mpz_gcd(gcd.get_mpz_t(),difference.get_mpz_t(),n.get_mpz_t());
        std::cout << mpz_sizeinbase(e.get_mpz_t(),2) << " " << first << " " << gcd << "\n";
    }
}
