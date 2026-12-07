// One representative 1+j*q per orbit for the indicated primitive-root Wieferich primes.
// Test exact equality of its cyclic derivative with a rational of denominator dividing 9*q^2.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <string>
using U=std::uint64_t;
using W=__uint128_t;

template<U q,U factor> int run(U first,U last,U small){
    if(first>last || last>=q)return 2;
    constexpr U base=q*q,m=factor*factor*base,den=9*base,scale=1000000000000000000ULL,L=q-1;
    U covered=0,prefixes=0,agreed=0,survivors=0,all_nine_prefixes=0;
    std::cout<<"{\"input_denominator\":"<<(q*factor)<<",\"small_modulus_remainder\":"<<small<<",\"candidate_output_cyclic_denominator_divides\":"<<den
             <<",\"representative_j_inclusive\":["<<first<<','<<last<<"],\"period\":"<<L<<",\"survivors\":[";
    for(U j=first;j<=last;++j){
        U start=1+j*q;
        if constexpr(factor==3){
            // base=q² equals seven modulo nine for this q; its inverse is four.
            static_assert(base%9==7);
            start+=base*((4*(9+small-start%9))%9);
        }
        U r=10*start;
        int previous=(int)(r/m);
        r%=m;
        U prefix=0;
        for(int i=0;i<18;++i){
            const U x=10*r;
            const int digit=(int)(x/m);
            r=x%m;
            prefix=10*prefix+std::abs(digit-previous);
            previous=digit;
        }
        ++covered;
        all_nine_prefixes+=(prefix==scale-1);
        const W left=(W)prefix*den;
        const U candidate=(U)((left+scale-1)/scale);
        const W right=(W)(prefix+1)*den;
        if((W)candidate*scale>=right)continue;
        ++prefixes;
        U remainder=(U)((W)candidate*scale-left);
        U matched=18;
        for(;matched<L;++matched){
            const U x=10*r, y=10*remainder;
            const int digit=(int)(x/m);
            const int expected=(int)(y/den);
            if(std::abs(digit-previous)!=expected)break;
            previous=digit;r=x%m;remainder=y%den;
        }
        agreed=std::max(agreed,matched);
        if(matched==L){
            if(survivors++)std::cout<<',';
            std::cout<<"{\"j\":"<<j<<",\"remainder\":"<<start<<",\"candidate_numerator\":"<<candidate
                     <<",\"reduced_denominator\":"<<(den/std::gcd(den,candidate))<<"}";
        }
    }
    std::cout<<"],\"orbits_checked\":"<<covered<<",\"prefix_digits\":18,\"prefix_candidates\":"<<prefixes
             <<",\"longest_matching_prefix_among_candidates\":"<<agreed
             <<",\"all_nine_prefixes\":"<<all_nine_prefixes<<"}\n";
    return 0;
}
int main(int argc,char** argv){
    if(argc!=4)return 2;
    U small=std::strtoull(argv[1],nullptr,10),first=std::strtoull(argv[2],nullptr,10),last=std::strtoull(argv[3],nullptr,10);
    if(small!=2 && small!=5 && small!=8)return 2;
    return run<56598313,3>(first,last,small);
}
