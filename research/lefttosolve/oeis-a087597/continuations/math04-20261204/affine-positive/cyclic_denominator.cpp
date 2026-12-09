// Exact all-reduced-numerator cyclic square-denominator test for an input slope d.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>
#include <gmpxx.h>

using U=std::uint64_t;
int main(int argc,char** argv){
    if(argc!=2)return 2;
    const U d=std::strtoull(argv[1],nullptr,10);
    if(d<=1 || d>20000 || std::gcd(d,U(10))!=1)return 2;
    const U modulus=d*d;
    std::vector<unsigned char> eligible(modulus);
    U distinct=0;
    // The square is computed with uint128 below to avoid overflow at the cap.
    for(U a=1;a<modulus;++a){
        if(std::gcd(a,d)!=1)continue;
        const U r=(U)(((__uint128_t)5*a*a)%modulus);
        if(!eligible[r]){eligible[r]=1;++distinct;}
    }
    U period=1;
    for(U r=10%modulus;r!=1;r=10*r%modulus)++period;
    mpz_class repunit;
    mpz_ui_pow_ui(repunit.get_mpz_t(),10,period);
    --repunit;
    U cycles=0,covered=0,checksum=0,survivors=0;
    std::cout<<"{\"d\":"<<d<<",\"modulus\":"<<modulus<<",\"period\":"<<period
             <<",\"distinct_eligible_remainders\":"<<distinct<<",\"survivors\":[";
    std::string word(period,'0');
    for(U start=1;start<modulus;++start){
        if(!eligible[start])continue;
        U r=start;
        int first=-1,prev=-1;
        for(U i=0;i<period;++i){
            if(eligible[r]){eligible[r]=0;++covered;}
            const int digit=10*r/modulus;
            r=10*r%modulus;
            if(i==0)first=digit;
            else word[i-1]=char('0'+std::abs(digit-prev));
            prev=digit;
        }
        if(r!=start)return 3;
        word[period-1]=char('0'+std::abs(prev-first));
        mpz_class n(word,10),g,den;
        mpz_gcd(g.get_mpz_t(),repunit.get_mpz_t(),n.get_mpz_t());
        mpz_divexact(den.get_mpz_t(),repunit.get_mpz_t(),g.get_mpz_t());
        checksum=(checksum*1009+start+mpz_fdiv_ui(den.get_mpz_t(),1000000007))%1000000007;
        if(mpz_perfect_square_p(den.get_mpz_t())){
            if(survivors++)std::cout<<',';
            std::cout<<"{\"start\":"<<start<<",\"reduced_denominator\":\""<<den<<"\"}";
        }
        ++cycles;
    }
    if(covered!=distinct)return 4;
    std::cout<<"],\"covered\":"<<covered<<",\"rotation_orbits\":"<<cycles
             <<",\"square_denominator_orbits\":"<<survivors<<",\"denominator_checksum_mod_1000000007\":"<<checksum<<"}\n";
}
