// For z a primitive fifth root put s=z+1/z, so s*s=1-s.
// (2+z)/(2+1/z) has trace (15+s)/11. At a prime l=4 mod 5
// the l-th power inverts this element, so its order divides l+1.
#include <gmpxx.h>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>

using Z = mpz_class;
struct Pair { Z x, y; };
static Z modulus;
static Pair sub(const Pair& a, const Pair& b) {
    return {(a.x-b.x)%modulus, (a.y-b.y)%modulus};
}
static Pair mul(const Pair& a, const Pair& b) {
    Z ac=a.x*b.x, bd=a.y*b.y;
    return {(ac+bd)%modulus, ((a.x+a.y)*(b.x+b.y)-ac-2*bd)%modulus};
}
static Z norm(const Pair& a) {
    return (a.x*a.x-a.x*a.y-a.y*a.y)%modulus;
}
static Z gcd_modulus(const Z& a) {
    Z d;
    mpz_gcd(d.get_mpz_t(),a.get_mpz_t(),modulus.get_mpz_t());
    return d;
}
static const Pair two={2,0};
// Returns z^n+z^(-n) from z+z^(-1), by adjacent Lucas values.
static Pair lucas(const Pair& trace, unsigned n) {
    Pair a=two, b=trace;
    if (n==0) return a;
    for (unsigned mask=1u<<(31-__builtin_clz(n)); mask; mask>>=1) {
        Pair middle=sub(mul(a,b),trace);
        if (n&mask) { a=middle; b=sub(mul(b,b),two); }
        else { b=middle; a=sub(mul(a,a),two); }
    }
    return a;
}
static std::vector<bool> sieve(unsigned n) {
    std::vector<bool> prime(n+1,true);
    prime[0]=prime[1]=false;
    for(unsigned p=2;p<=n/p;++p) if(prime[p])
        for(unsigned j=p*p;j<=n;j+=p) prime[j]=false;
    return prime;
}
static bool detected(const Z& d, const char* stage, unsigned index) {
    if(d==1) return false;
    std::cout<<stage<<(d==modulus?" saturated":" proper")<<" index="<<index<<" gcd="<<d<<std::endl;
    return true;
}
int main(int argc,char** argv) {
    if(argc!=4) return 2;
    const unsigned exponent=std::stoul(argv[1]), b1=std::stoul(argv[2]), b2=std::stoul(argv[3]);
    if(b1<210 || b2<b1 || b2>100000000) return 2;
    if(exponent==0) { modulus=Z(59)*1000003; }
    else if(exponent==1) { modulus=Z(20219)*1000003; }
    else { if(exponent!=512 && exponent!=1024) return 2; mpz_ui_pow_ui(modulus.get_mpz_t(),17,exponent); modulus=(modulus+1)/2; }
    Z inv,den=11;
    if(!mpz_invert(inv.get_mpz_t(),den.get_mpz_t(),modulus.get_mpz_t())) return 3;
    Pair t={(15*inv)%modulus,inv};
    auto prime=sieve(b2);
    std::cout<<"exponent="<<exponent<<" B1="<<b1<<" B2="<<b2<<std::endl;
    unsigned count=0;
    for(unsigned p=2;p<=b1;++p) if(prime[p]) {
        unsigned pow=p;
        while(pow<=b1/p) pow*=p;
        t=lucas(t,pow);
        if((++count%256)==0 && detected(gcd_modulus(norm(sub(t,two))),"stage1",p)) return 0;
    }
    if(detected(gcd_modulus(norm(sub(t,two))),"stage1",b1)) return 0;
    std::cout<<"stage1 prime_powers="<<count<<" gcd=1"<<std::endl;
    constexpr unsigned D=210;
    std::array<Pair,D/2+1> babies;
    babies[0]=two; babies[1]=t;
    for(unsigned j=2;j<=D/2;++j) babies[j]=sub(mul(t,babies[j-1]),babies[j-2]);
    Pair unit=lucas(t,D);
    unsigned k=(b1+D/2)/D;
    Pair prev=lucas(unit,k-1),cur=lucas(unit,k);
    Z prod=1;
    unsigned pairs=0;
    for(;k*D<=b2+D/2;++k) {
        for(unsigned j=1;j<D/2;++j) {
            unsigned hi=k*D+j,lo=k*D-j;
            if(!((hi>b1 && hi<=b2 && prime[hi])||(lo>b1 && lo<=b2 && prime[lo]))) continue;
            prod=(prod*norm(sub(cur,babies[j])))%modulus;
            ++pairs;
        }
        if(k%100==0 && detected(gcd_modulus(prod),"stage2",k*D)) return 0;
        Pair nxt=sub(mul(unit,cur),prev);prev=cur;cur=nxt;
    }
    if(detected(gcd_modulus(prod),"stage2",b2)) return 0;
    std::cout<<"stage2 distinct_pairs="<<pairs<<" gcd=1"<<std::endl;
}
