// Recover possible large-order prime factors before testing a full Fermat congruence.
#include <gmpxx.h>
#include <iostream>
#include <vector>

int main() {
    mpz_class small, limit, period, start;
    unsigned long order, classes;
    if (!(std::cin >> small >> order >> limit >> period >> classes)) return 2;
    unsigned long long count = 0, nontrivial = 0;
    std::vector<mpz_class> passing;
    mpz_class const three = 3;
    mpz_class fourth, modulus, residual, residue, divisor;
    for (unsigned long i = 0; i < classes; ++i) {
        if (!(std::cin >> start) || start <= 0 || start >= period) return 3;
        for (mpz_class k = start; k <= limit; k += period) {
            ++count;
            mpz_pow_ui(fourth.get_mpz_t(), k.get_mpz_t(), 4);
            modulus = fourth + 1;
            residual = modulus / (2 * small);
            mpz_powm_ui(residue.get_mpz_t(), three.get_mpz_t(), order, residual.get_mpz_t());
            residue -= 1;
            mpz_gcd(divisor.get_mpz_t(), residue.get_mpz_t(), residual.get_mpz_t());
            if (divisor <= 1) continue;
            ++nontrivial;
            mpz_powm(residue.get_mpz_t(), three.get_mpz_t(), fourth.get_mpz_t(), modulus.get_mpz_t());
            if (residue == 1) passing.push_back(k);
        }
    }
    std::cout << "{\"tested\":" << count << ",\"nontrivialOrderGCD\":" << nontrivial
              << ",\"passingParameters\":[";
    for (size_t i = 0; i < passing.size(); ++i) {
        if (i) std::cout << ',';
        std::cout << '"' << passing[i] << '"';
    }
    std::cout << "]}\n";
}
