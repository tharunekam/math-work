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
    const Z mark[]={2,13313,39937,Z("1238926361552897"),Z("93461639715357977769163558199606896584051237541638188580280321"),10321};
    Z base=power(C,63);
    for(const Z& v:mark){ Z p=1;while(p*v<=C+1)p*=v;base*=p; }
    Z d;
    unsigned count;
    while(std::cin>>d>>count){
        if(d%4!=3 || count==0)return 2;
        Z e=base;
        bool included=false;
        for(unsigned k=0;k<count;k++){Z p;if(!(std::cin>>p) || p<=1)return 2;e*=p;included|=p==d;}
        if(!included)return 2;
        const Z den=4-d;
        Z inv;
        if(!mpz_invert(inv.get_mpz_t(),den.get_mpz_t(),C.get_mpz_t()))return 3;
        const Z trace=mod(2*(4+d)*inv,C),x=scalar(trace,e,C),y=quadratic(trace,e,C);
        if(x!=y)return 4;
        const Z m=x-2;
        Z g;mpz_gcd(g.get_mpz_t(),m.get_mpz_t(),C.get_mpz_t());
        std::cout<<d<<' '<<mpz_sizeinbase(e.get_mpz_t(),2)<<' '<<trace<<' '<<x<<' '<<g<<std::endl;
    }
}
