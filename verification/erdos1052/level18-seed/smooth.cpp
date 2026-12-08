// Pollard p-1 on the odd part of 53^(2^18)+1. Each checkpoint tests
// exponent 2^64 times the lcm of all odd integers through its bound.
#include <gmpxx.h>
#include <array>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    const std::array<unsigned, 4> bounds{64, 256, 1024, 4096};
    std::vector<bool> composite(bounds.back() + 1);
    for (unsigned p = 3; p * p <= bounds.back(); p += 2)
        if (!composite[p])
            for (unsigned i = p * p; i <= bounds.back(); i += 2 * p)
                composite[i] = true;

    mpz_class modulus;
    mpz_ui_pow_ui(modulus.get_mpz_t(), 53, 262144);
    modulus = (modulus + 1) / 2;
    mpz_class previous = 1, residue = 2;
    for (auto bound : bounds) {
        mpz_class exponent = 1;
        mpz_mul_2exp(exponent.get_mpz_t(), exponent.get_mpz_t(), 64);
        for (unsigned p = 3; p <= bound; p += 2) {
            if (composite[p]) continue;
            unsigned power = p;
            while (power <= bound / p) power *= p;
            exponent *= power;
        }
        mpz_class increment = exponent / previous;
        if (increment * previous != exponent) return 2;
        mpz_powm(residue.get_mpz_t(), residue.get_mpz_t(),
                 increment.get_mpz_t(), modulus.get_mpz_t());
        mpz_class minusOne = residue - 1, factor;
        mpz_gcd(factor.get_mpz_t(), minusOne.get_mpz_t(), modulus.get_mpz_t());
        std::cout << "B=" << bound
                  << " exponent_bits=" << mpz_sizeinbase(exponent.get_mpz_t(), 2)
                  << " residue_mod_1000000007=" << mpz_fdiv_ui(residue.get_mpz_t(), 1000000007)
                  << " gcd=";
        if (factor == modulus) std::cout << "whole_modulus";
        else std::cout << factor;
        std::cout << std::endl;
        if (factor != 1) break;
        previous = exponent;
    }
}
