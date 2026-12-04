// Exact lower cutoff for every selected target. Read native uint64_t candidates on little-endian x86.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <utility>
#include <vector>

using u64=uint64_t;
using u128=__uint128_t;
// Montgomery reduction with radix 2^64. All tested n are below 2^62, so the
// two summands in the 128-bit reduction never overflow.
struct Montgomery {
    u64 modulus, negative_inverse, one;
    explicit Montgomery(u64 n) : modulus(n), negative_inverse(1), one((-n)%n) {
        for(int i=0;i<6;++i) negative_inverse*=2-n*negative_inverse;
        negative_inverse=0-negative_inverse;
    }
    u64 mul(u64 a,u64 b) const {
        u128 product=(u128)a*b;
        u64 factor=(u64)product*negative_inverse;
        u64 reduced=(product+(u128)factor*modulus)>>64;
        return reduced>=modulus ? reduced-modulus : reduced;
    }
    u64 power(unsigned base,u64 exponent) const {
        u64 value=(u128)base*one%modulus;
        u64 result=one;
        while(exponent) {
            if(exponent&1) result=mul(result,value);
            value=mul(value,value);
            exponent>>=1;
        }
        return result;
    }
};
static bool prime(u64 n) {
    static const std::array<unsigned,12> bases={2,3,5,7,11,13,17,19,23,29,31,37};
    if(n<2)return false;
    for(unsigned a:bases) if(n%a==0)return n==a;
    u64 d=n-1;
    int s=__builtin_ctzll(d);
    d>>=s;
    Montgomery mont(n);
    const u64 minus_one=n-mont.one;
    for(unsigned a:bases) {
        u64 x=mont.power(a,d);
        if(x==mont.one||x==minus_one)continue;
        bool passed=false;
        for(int j=1;j<s;++j) {
            x=mont.mul(x,x);
            if(x==minus_one){passed=true;break;}
        }
        if(!passed)return false;
    }
    return true;
}

int main(int argc,char**argv) {
    if(argc==2 && std::string(argv[1])=="--prime-input") {
        for(u64 n;std::cin>>n;) {
            if(n>=(u64(1)<<62))throw std::runtime_error("outside checked range");
            std::cout<<prime(n)<<'\n';
        }
        return 0;
    }
    if(argc!=6)throw std::runtime_error("usage: scan candidates.bin shifts.txt hit-cutoff sieve-bound output.tsv");
    std::ifstream input(argv[1],std::ios::binary), shift_input(argv[2]);
    if(!input||!shift_input)throw std::runtime_error("missing input");
    const unsigned threshold=std::stoul(argv[3]),bound=std::stoul(argv[4]);
    std::ofstream out(argv[5]);
    out<<"n\tproven_prime_shifts\n";
    std::vector<u64> shifts;
    for(u64 v;shift_input>>v;)shifts.push_back(v);
    unsigned words=(shifts.size()+63)/64;
    std::vector<unsigned> primes;
    std::vector<std::vector<u64>> tables;
    std::vector<bool> composite(bound+1);
    for(unsigned p=2;p<=bound;++p) {
        if(composite[p])continue;
        for(unsigned i=2*p;i<=bound;i+=p)composite[i]=true;
        primes.push_back(p);
        std::vector<u64> tab(p*words);
        for(size_t k=0;k<shifts.size();++k)tab[(shifts[k]%p)*words+k/64]|=u64(1)<<(k%64);
        tables.push_back(std::move(tab));
    }
    unsigned long targets=0,below=0;
    std::vector<u64> killed(words);
    for(u64 n;input.read(reinterpret_cast<char*>(&n),sizeof(n));) {
        if(n<2 || n>=(u64(1)<<62))throw std::runtime_error("unexpected bitheight");
        ++targets;
        std::fill(killed.begin(),killed.end(),0);
        for(size_t j=0;j<primes.size();++j) {
            unsigned r=n%primes[j];
            const u64* mask=&tables[j][r*words];
            for(unsigned w=0;w<words;++w)killed[w]|=mask[w];
        }
        unsigned hits=0;
        for(unsigned w=0;w<words && hits<threshold;++w) {
            u64 bits=~killed[w];
            while(bits&&hits<threshold) {
                unsigned b=__builtin_ctzll(bits);
                bits&=bits-1;
                size_t i=w*64+b;
                if(i>=shifts.size()||n<shifts[i]||n-shifts[i]<=2)continue;
                if(prime(n-shifts[i]))++hits;
            }
        }
        if(hits<threshold){out<<n<<'\t'<<hits<<'\n';++below;}
    }
    if(!input.eof()||!out)throw std::runtime_error("I/O failure");
    std::cout<<"tested="<<targets<<" all with at least "<<threshold<<" proven distinct prime shifts except "<<below
             <<" records in the output (unfiltered verification needed for each exception).\n";
}
