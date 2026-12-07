#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <string>
#include <vector>

using U64 = std::uint64_t;

U64 decimal_scale(U64 value) {
    U64 scale = 10;
    while (value >= scale) scale *= 10;
    return scale;
}

struct Prefix {
    U64 encoding;
    unsigned largest;
};

Prefix encode(unsigned f, const std::vector<std::uint16_t>& spf) {
    unsigned rest = f;
    U64 value = 0;
    unsigned largest = 0;
    while (rest > 1) {
        unsigned p = spf[rest / 2] ? spf[rest / 2] : rest;
        unsigned e = 0;
        do {
            rest /= p;
            ++e;
        } while (rest % p == 0);
        largest = p;
        if (value > f / decimal_scale(p)) return {f + 1ULL, largest};
        value = value * decimal_scale(p) + p;
        if (value > f / decimal_scale(e)) return {f + 1ULL, largest};
        value = value * decimal_scale(e) + e;
    }
    return {value, largest};
}

int main(int argc, char** argv) {
    if (argc != 3 && argc != 4) { std::cerr << "usage: prefix_search MAX_F MAX_DIGITS\n"; return 2; }
    unsigned limit = std::stoul(argv[1]), lengths = std::stoul(argv[2]);
    if (limit < 11 || limit > 100000000 || lengths == 0 || lengths > 200000) return 2;
    bool list_only = argc == 4 && std::string(argv[3]) == "list";
    std::vector<std::uint16_t> spf(limit/2+1);
    for (unsigned p=3; U64(p)*p<=limit; p+=2) {
        if (spf[p/2]) continue;
        for (unsigned j=p*p; j<=limit; j+=2*p) if (!spf[j/2]) spf[j/2]=p;
    }
    U64 prefixes=0, integral=0, ordered=0, probable=0;
    for (unsigned f=11; f<=limit; f+=2) {
        if (f%5==0) continue;
        Prefix a=encode(f,spf);
        U64 c=a.encoding, d=f-10;
        if (10*c>=d || 100*c<d || std::gcd(10*c,d)!=1) continue;
        ++prefixes;
        if (list_only) {
            std::cout << f << " " << c << " " << a.largest << "\n";
            continue;
        }
        U64 r=10*c%d;
        for (unsigned l=1;l<=lengths;++l) {
            r = 10*r % d;
            if (r+1 != d) continue;
            ++integral;
            mpz_class pow10, q, numerator;
            mpz_ui_pow_ui(pow10.get_mpz_t(),10,l);
            numerator = (10*c)*pow10+1;
            mpz_divexact_ui(q.get_mpz_t(),numerator.get_mpz_t(),d);
            if (q <= a.largest || q >= pow10 || 10*q < pow10) continue;
            ++ordered;
            if (mpz_probab_prime_p(q.get_mpz_t(),35)==0) {
                if (argc==4) {
                    unsigned factor=0, witness=0;
                    for (unsigned k=2; k<=50000; ++k) {
                        if (mpz_divisible_ui_p(q.get_mpz_t(),k)) { factor=k; break; }
                    }
                    if (!factor) {
                        mpz_class qm=q-1,v;
                        for (unsigned k=2; k<=256; ++k) {
                            mpz_class b=k;
                            mpz_powm(v.get_mpz_t(),b.get_mpz_t(),qm.get_mpz_t(),q.get_mpz_t());
                            if (v!=1) {witness=k;break;}
                        }
                    }
                    std::cout<<"COMPOSITE F="<<f<<" C="<<c<<" L="<<l<<" divisor="<<factor<<" fermat_base="<<witness<<"\n";
                }
                continue;
            }
            ++probable;
            mpz_class n=f*q;
            if (n != numerator + 10*q) throw std::logic_error("encoding mismatch");
            std::cout << "CANDIDATE F="<<f<<" C="<<c<<" L="<<l<<" q="<<q<<" n="<<n<<"\n"<<std::flush;
        }
    }
    if (list_only) return 0;
    std::cout << "max_prefix="<<limit<<" max_digits="<<lengths<<" eligible_prefixes="<<prefixes
              <<" integral="<<integral<<" ordered="<<ordered<<" probable_primes="<<probable<<"\n";
}
