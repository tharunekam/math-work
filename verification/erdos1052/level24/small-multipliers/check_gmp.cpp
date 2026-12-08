#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <gmp.h>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Index = std::uint64_t;
constexpr Index stride = Index{1} << 25;
constexpr unsigned long exponent = 1UL << 24;
constexpr std::array<unsigned long,3> multipliers{1,5,7};
constexpr unsigned sieveBound = 10000;
constexpr Index blockSize = 1000000;
static_assert(std::numeric_limits<unsigned long>::digits >= 64);

struct SieveClass { unsigned prime, residue; };

std::vector<SieveClass> sieveClasses() {
    std::vector<SieveClass> result;
    for (unsigned p = 3; p <= sieveBound; p += 2) {
        bool prime = true;
        for (unsigned trial = 3; trial <= p/trial; trial += 2)
            if (p % trial == 0) { prime = false; break; }
        if (!prime) continue;
        // Start at -1 and divide by 2 modulo p exactly 25 times.
        unsigned r = p-1;
        for (unsigned i = 0; i < 25; ++i) r = (r + (r%2)*p)/2;
        if ((stride*r+1)%p != 0) throw std::logic_error("invalid sieve class");
        result.push_back({p,r});
    }
    return result;
}

int main(int argc, char** argv) {
    if (argc != 3) throw std::invalid_argument("usage: check_gmp FIRST_J LAST_J");
    const Index first = std::stoull(argv[1]), last = std::stoull(argv[2]);
    if (first == 0 || first > last || last > (std::numeric_limits<Index>::max()-1)/stride)
        throw std::invalid_argument("invalid j interval");
    const auto sieve = sieveClasses();
    mpz_t base, modulus, power;
    mpz_init_set_ui(base,53);
    mpz_inits(modulus,power,nullptr);
    Index survivors = 0, hits = 0;
    for (Index low = first; low <= last; low += blockSize) {
        const Index high = std::min(last,low+blockSize-1);
        std::vector<char> alive(high-low+1,1);
        for (auto [p,r] : sieve) {
            const Index offset = (r+p-low%p)%p;
            for (Index k = offset; k < alive.size(); k += p) alive[k] = 0;
        }
        for (Index k = 0; k < alive.size(); ++k) {
            if (!alive[k]) continue;
            ++survivors;
            const Index j = low+k, q = stride*j+1;
            mpz_set_ui(modulus,q);
            for (unsigned long d : multipliers) {
                mpz_powm_ui(power,base,exponent*d,modulus);
                if (mpz_cmp_ui(power,q-1) == 0) {
                    std::cout << "hit " << d << ' ' << j << ' ' << q << '\n';
                    ++hits;
                }
            }
        }
    }
    std::cout << "j_min " << first << "\nj_max " << last << "\nsieve_bound " << sieveBound
              << "\nsurviving_candidates " << survivors << "\ncofactors 1 5 7\npowm_checks "
              << survivors*multipliers.size() << "\nhits " << hits << '\n';
    mpz_clears(base,modulus,power,nullptr);
}
