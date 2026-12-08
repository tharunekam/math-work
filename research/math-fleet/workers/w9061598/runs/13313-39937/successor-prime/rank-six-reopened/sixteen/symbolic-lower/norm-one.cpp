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

int main(){
 const Z C=(power(2,3328)+1)/((power(2,256)+1)*13313*39937);
 const Z E=26626*C, threshold=power(2,56);
 const unsigned primes[]={5,7,11,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137};
 for(unsigned a=1;a<=63;a+=2){
   const Z N=C*power(26626,a)+1;
   for(const unsigned d:primes){
     Z common=N;
     for(unsigned u=1;u<=32&&common>=threshold;u++){
       const Z diff=Z(u)*u-d; Z inv;
       if(!mpz_invert(inv.get_mpz_t(),diff.get_mpz_t(),N.get_mpz_t()))continue;
       const Z trace=mod(2*(Z(u)*u+d)*inv,N);
       const Z z=scalar(trace,E,N),w=quadratic(trace,E,N);
       if(z!=w)return 2;
       Z gap=z-2,g;
       mpz_gcd(g.get_mpz_t(),gap.get_mpz_t(),N.get_mpz_t());
       mpz_gcd(common.get_mpz_t(),common.get_mpz_t(),g.get_mpz_t());
       std::cout<<a<<' '<<d<<' '<<u<<' '<<trace<<' '<<z<<' '<<g<<' '<<common<<std::endl;
     }
     if(common>=threshold)return 3;
   }
 }
}
