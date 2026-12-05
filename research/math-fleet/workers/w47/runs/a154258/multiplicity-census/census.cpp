#include <gmpxx.h>
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <limits>
#include <map>
#include <set>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Digit = std::uint16_t;

struct Bucket {
    U count = 0, first = 0, last = 0;
    void add(U n) {
        if (!count) first = n;
        last = n;
        ++count;
    }
};

mpz_class pack(const std::vector<Digit>& digits) {
    mpz_class x;
    mpz_import(x.get_mpz_t(), digits.size(), -1, sizeof(Digit), 0, 0, digits.data());
    return x;
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("usage: census upper_endpoint");
    const U high = std::stoull(argv[1]);
    if (high < 5 || high > 1000000000ULL) throw std::invalid_argument("supported range 5 to 10^9");
    const U length = high/2+1;
    std::vector<Digit> digits(length,1);
    digits[0] = 0;
    for (U p=3; p*p<=high; p+=2)
        if (digits[p/2])
            for (U j=p*p/2; j<length; j+=p) digits[j] = 0;
    const mpz_class primes = pack(digits);
    std::vector<U> fib = {0,1};
    while (fib.back()<=high) fib.push_back(fib.back()+fib[fib.size()-2]);
    std::map<U,Digit> multiplicity;
    for (std::size_t i=2; i<fib.size() && fib[i]<=high; ++i) {
        for (std::size_t j=2; j<fib.size() && fib[j]*fib[j]<=high-fib[i]; ++j) {
            if ((fib[i]|fib[j])&1) ++multiplicity[fib[i]+fib[j]*fib[j]];
        }
    }
    for (U e=0; e<2; ++e) {
        for (bool ordered : {false,true}) {
            std::fill(digits.begin(),digits.end(),0);
            U mass=0;
            for (const auto& [d,v] : multiplicity) {
                if (d%2!=e) continue;
                digits[d/2] = ordered ? v : 1;
                mass += digits[d/2];
            }
            if (mass>std::numeric_limits<Digit>::max()) throw std::logic_error("carry bound");
            mpz_class counts = pack(digits)*primes;
            const U terms = (high-1-e)/2+1;
            mpz_fdiv_r_2exp(counts.get_mpz_t(),counts.get_mpz_t(),16*terms);
            std::fill(digits.begin(),digits.end(),0);
            std::size_t size=0;
            mpz_export(digits.data(),&size,-1,sizeof(Digit),0,0,counts.get_mpz_t());
            if (size>terms) throw std::logic_error("coefficient export");
            std::map<Digit,Bucket> hist;
            U sum=0;
            for (U i=0;i<terms;++i) {
                const U n=2*i+1+e;
                if (n<5) continue;
                hist[digits[i]].add(n);
                sum+=digits[i];
            }
            std::cout << "CENSUS " << high << ' ' << (1-e) << ' ' << ordered << ' ' << mass << ' ' << sum << '\n';
            for (const auto& [k,b] : hist)
                std::cout << k << ' ' << b.count << ' ' << b.first << ' ' << b.last << '\n';
        }
    }
}
