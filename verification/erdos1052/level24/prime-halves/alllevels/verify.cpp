#include <gmpxx.h>
#include <iostream>
#include <stdexcept>

int main(int argc, char **argv) {
    if (argc != 2) return 2;
    unsigned j = std::stoul(argv[1]);
    if (j < 1 || j > 9) return 2;
    unsigned long A = 1UL << j, exponent = 35UL << (j + 2);
    mpz_class large, small;
    mpz_ui_pow_ui(large.get_mpz_t(), A, exponent);
    mpz_ui_pow_ui(small.get_mpz_t(), A - 1, exponent);
    const mpz_class D = large - small;
    mpz_class x;
    mpz_ui_pow_ui(x.get_mpz_t(), 53, 35);
    x %= D;
    unsigned k = 0;
    std::cout << "depth\tlevel\tgcd\tpure_form_divisors_s_q\n";
    for (;; ++k) {
        // q > 2^(5*s), q <= D < 2^(j*exponent), and 2^(k-j-1) divides s
        // when k >= j+1. Once this bound fails, all larger k are excluded.
        if (k >= j + 1 && (5UL << (k - j - 1)) >= j * exponent) break;
        mpz_class g, plus_one = x + 1;
        mpz_gcd(g.get_mpz_t(), D.get_mpz_t(), plus_one.get_mpz_t());
        std::cout << j << '\t' << k << '\t' << g << '\t';
        mpz_class power = 53;
        for (unsigned s = 1;; ++s, power *= 53) {
            mpz_class q = A * (power - 1) + 1;
            if (q > g) break;
            if (g % q == 0) std::cout << s << ':' << q << ',';
        }
        std::cout << '\n';
        x = (x * x) % D;
    }
    if (!std::cout) throw std::runtime_error("output failed");
}
