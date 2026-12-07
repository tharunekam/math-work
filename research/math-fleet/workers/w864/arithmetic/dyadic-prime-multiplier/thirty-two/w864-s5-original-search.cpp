#include <gmpxx.h>
#include <cmath>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <vector>

mpz_class power_mod(const mpz_class& a, const mpz_class& e, const mpz_class& n) {
    mpz_class r;
    mpz_powm(r.get_mpz_t(),a.get_mpz_t(),e.get_mpz_t(),n.get_mpz_t());
    return r;
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    const unsigned lo=std::stoul(argv[1]), hi=std::stoul(argv[2]);
    if (lo<3 || lo>hi || hi>1000000000U) return 2;
    std::vector<bool> prime(hi+1,true);
    for (unsigned p=2; uint64_t(p)*p<=hi; ++p)
        if (prime[p]) for (uint64_t d=uint64_t(p)*p;d<=hi;d+=p) prime[d]=false;
    uint64_t primes=0,fail=0,trial=0,lucas=0,extra=0,unresolved=0,witnesses=0;
    for (unsigned l=lo;l<=hi;++l) {
        if (!prime[l]) continue;
        ++primes;
        const mpz_class k=mpz_class(32)*l;
        const mpz_class t=k*k,e=t*t,n=e+1;
        const mpz_class r=power_mod(3,e,n);
        if (r!=1) {++fail;continue;}
        if(l<=32) {
            bool composite=false;
            for(unsigned long d=2;d<=t.get_ui();++d)
                if(mpz_divisible_ui_p(n.get_mpz_t(),d)) {composite=true;break;}
            if(composite){++witnesses;std::cout<<"COMPOSITE BASE-3 PASS "<<l<<" "<<n<<"\n";}
            else ++trial;
            continue;
        }
        bool classified=false;
        // For every prime divisor p of n, a^e=1 and gcd(a^(e/l)-1,n)=1
        // force l^4 | p-1. For l>32 this implies p>sqrt(n).
        for (unsigned i=0;i<128 && !classified;++i) {
            unsigned a=i==0?3:(i==1?2:i+2);
            mpz_class residue=(i==0)?r:power_mod(a,e,n);
            if (residue!=1) {
                ++witnesses;std::cout<<"COMPOSITE BASE-3 PASS "<<l<<" "<<n<<" other base "<<a<<"\n";
                classified=true;break;
            }
            mpz_class reduced=power_mod(a,e/l,n)-1,g;
            mpz_gcd(g.get_mpz_t(),reduced.get_mpz_t(),n.get_mpz_t());
            if(g==1) {++lucas;extra+=i!=0;classified=true;break;}
            if(g!=n) {
                ++witnesses;std::cout<<"COMPOSITE BASE-3 PASS "<<l<<" "<<n<<" factor "<<g<<"\n";
                classified=true;break;
            }
        }
        if(!classified){++unresolved;std::cout<<"UNRESOLVED "<<l<<" "<<n<<"\n";}
    }
    std::cout<<"{\"first\":"<<lo<<",\"last\":"<<hi<<",\"odd_primes\":"<<primes
        <<",\"base_three_failures\":"<<fail<<",\"prime_by_trial\":"<<trial
        <<",\"prime_by_order\":"<<lucas<<",\"used_another_base\":"<<extra
        <<",\"composite_passes\":"<<witnesses<<",\"unresolved\":"<<unresolved<<"}\n";
    return unresolved||witnesses||primes!=fail+trial+lucas+witnesses+unresolved;
}
