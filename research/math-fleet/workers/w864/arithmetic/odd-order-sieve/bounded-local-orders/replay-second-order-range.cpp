// An independent scan: enumerate k = E0*t and test the unreduced Fermat exponent.
#include <gmpxx.h>
#include <iostream>
#include <set>
#include <vector>

struct Case { unsigned long order; std::vector<unsigned long> primes, small_orders; };

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    const mpz_class limit(argv[1]), three = 3;
    const std::vector<Case> cases = {
        {8093,{797161},{13}}, {1594321,{797161},{13}}, {727777,{363889},{19}},
        {202361,{797161,363889},{13,19}}, {2866937,{797161,363889},{13,19}},
        {580156238257UL,{797161,363889},{13,19}}
    };
    std::cout << "[";
    bool first_output = true;
    for (const auto& c : cases) {
        mpz_class factor(c.order);
        for (auto ord : c.small_orders) mpz_lcm_ui(factor.get_mpz_t(),factor.get_mpz_t(),ord);
        std::vector<mpz_class> residues{0};
        mpz_class period = 1;
        for (unsigned long p : c.primes) {
            std::vector<unsigned long> hits;
            unsigned long f = mpz_fdiv_ui(factor.get_mpz_t(),p);
            for (unsigned long t = 0; t < p; ++t) {
                unsigned long a = t*f%p;
                a = a*a%p;
                if (a*a%p == p-1) hits.push_back(t);
            }
            if (hits.size() != 4) return 3;
            mpz_class prime(p), inverse;
            if (!mpz_invert(inverse.get_mpz_t(),period.get_mpz_t(),prime.get_mpz_t())) return 4;
            std::vector<mpz_class> next;
            for (const auto& old : residues) for (auto h : hits) {
                mpz_class shift = (h-old)*inverse;
                mpz_mod(shift.get_mpz_t(),shift.get_mpz_t(),prime.get_mpz_t());
                next.push_back(old+period*shift);
            }
            residues.swap(next);
            period *= p;
        }
        unsigned long long count = 0;
        std::set<mpz_class> hits;
        mpz_class fourth, modulus, val;
        for (const auto& r : residues) {
            for (int i = 0; i < 24; ++i) {
                mpz_class start = factor*(r+i*period);
                unsigned long mod = mpz_fdiv_ui(start.get_mpz_t(),24);
                if (mod!=1 && mod!=5 && mod!=19 && mod!=23) continue;
                mpz_class step = 24*factor*period;
                for (mpz_class k = start; k <= limit; k += step) {
                    ++count;
                    mpz_pow_ui(fourth.get_mpz_t(),k.get_mpz_t(),4);
                    modulus = fourth+1;
                    mpz_powm(val.get_mpz_t(),three.get_mpz_t(),fourth.get_mpz_t(),modulus.get_mpz_t());
                    if (val==1) hits.insert(k);
                }
            }
        }
        if (!first_output) std::cout << ',';
        first_output = false;
        std::cout << "{\"order\":" << c.order << ",\"tested\":" << count << ",\"passingParameters\":[";
        bool first_hit = true;
        for (const auto& k : hits) {
            if (!first_hit) std::cout << ',';
            first_hit=false;
            std::cout << '"' << k << '"';
        }
        std::cout << "]}" << std::flush;
    }
    std::cout << "]\n";
}
