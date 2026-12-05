// Independent direct trial division and modular exponentiation for the unrestricted table.
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;

static bool prime(U n, const std::vector<unsigned>& primes) {
    if (n < 2) return false;
    for (U p : primes) {
        if (p*p > n) return true;
        if (n % p == 0) return false;
    }
    return true;
}

static U power_mod(U a, U n, U modulus) {
    U v = 1;
    for (; n; n >>= 1) {
        if (n & 1) v = (v*a) % modulus;
        a = (a*a) % modulus;
    }
    return v;
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("expected the factor TSV path");
    const U stop = 100000000000, step = 161280;
    std::vector<unsigned> primes;
    for (unsigned n = 2; U(n)*n <= 2*stop+3; ++n)
        if (prime(n, primes)) primes.push_back(n);
    std::ifstream rows(argv[1]);
    std::string header;
    if (!std::getline(rows, header) || header != "s\te1\te2\tform\tdivisor")
        throw std::runtime_error("incorrect table header");
    U seen=0, required=0, largest=0;
    for (U s = step-1; s < stop; s += step) {
        ++seen;
        if (!prime(2*s+1, primes) || !prime(2*s+3, primes)) continue;
        U row, e1, e2, number, factor;
        if (!(rows >> row >> e1 >> e2 >> number >> factor)
            || row != s || e1 != 2*s+1 || e2 != 2*s+3 || number < 1 || number > 30
            || factor < 2 || factor > 1000000 || !prime(factor, primes))
            throw std::runtime_error("incorrect progression or factor row at " + std::to_string(s));
        const U x = power_mod(4, s, factor);
        const U value = number == 1 ? 2*x + factor-1
                       : number == 2 ? 4*x + 2*factor-3
                       : 1 + power_mod(2, number-2, factor)*(4*x + factor-1);
        // All actual values exceed 4^s, and s>=161279 already exceeds the
        // bit length of any permitted positive divisor.
        if (value % factor || s < 100)
            throw std::runtime_error("invalid modular divisor at " + std::to_string(s));
        ++required;
        if (factor > largest) largest = factor;
    }
    std::string tail;
    if (rows >> tail) throw std::runtime_error("extraneous rows");
    if (seen != 620039 || required != 18282 || largest != 739)
        throw std::runtime_error("unexpected audited totals");
    std::cout << seen << " progression entries, " << required
              << " exact twin-exponent entries, all factored; largest divisor " << largest << '\n';
}
