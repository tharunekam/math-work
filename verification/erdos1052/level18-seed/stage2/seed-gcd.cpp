// Exact arithmetic for the pure and triple level-18 seeds.
#include <gmpxx.h>
#include <iostream>
#include <string>

int main(int argc, char** argv) {
    const bool output_inverse = argc == 2 && std::string(argv[1]) == "--inverse-hex";
    if (argc != 1 && !output_inverse) return 2;
    constexpr unsigned m = 262144;
    mpz_class power, mersenne;
    mpz_ui_pow_ui(power.get_mpz_t(), 53, m);
    mpz_ui_pow_ui(mersenne.get_mpz_t(), 2, 6 * m);
    mersenne -= 1;
    const mpz_class pure = (power + 1) / 2;
    const mpz_class triple = power * (power - 1) + 1;
    mpz_class unitary_sum;
    mpz_ui_pow_ui(unitary_sum.get_mpz_t(), 53, 3 * m);
    unitary_sum += 1;
    if (2 * pure * triple != unitary_sum) return 1;

    mpz_class gcd, pure_gcd, triple_gcd, inverse;
    mpz_gcd(gcd.get_mpz_t(), unitary_sum.get_mpz_t(), mersenne.get_mpz_t());
    mpz_gcd(pure_gcd.get_mpz_t(), pure.get_mpz_t(), mersenne.get_mpz_t());
    mpz_gcd(triple_gcd.get_mpz_t(), triple.get_mpz_t(), mersenne.get_mpz_t());
    if (gcd != 1 || pure_gcd != 1 || triple_gcd != 1) return 1;
    if (!mpz_invert(inverse.get_mpz_t(), unitary_sum.get_mpz_t(), mersenne.get_mpz_t())) return 1;
    const mpz_class quotient = (unitary_sum * inverse - 1) / mersenne;
    if (unitary_sum * inverse - mersenne * quotient != 1) return 1;
    if (output_inverse) {
        std::cout << inverse.get_str(16) << '\n';
        return 0;
    }
    constexpr unsigned fingerprint_modulus = 1000000007;
    std::cout << "GMP=" << gmp_version << " m=" << m << '\n'
              << "sum_exponent=" << 3*m << " mersenne_exponent=" << 6*m << '\n'
              << "sum_gcd=" << gcd << " pure_gcd=" << pure_gcd
              << " triple_gcd=" << triple_gcd << '\n'
              << "bezout_difference=1 inverse_mod_1000000007="
              << mpz_fdiv_ui(inverse.get_mpz_t(), fingerprint_modulus)
              << " quotient_mod_1000000007="
              << mpz_fdiv_ui(quotient.get_mpz_t(), fingerprint_modulus) << '\n';
}
