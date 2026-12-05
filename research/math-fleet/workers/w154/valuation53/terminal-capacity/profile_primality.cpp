// Optional GMP compositeness filter for the independent prime-profile replay.
#include <gmp.h>

extern "C" int profile_possible_prime(const char *decimal) {
    mpz_t value;
    mpz_init(value);
    if (mpz_set_str(value, decimal, 10) != 0) {
        mpz_clear(value);
        return -1;
    }
    const int result = mpz_probab_prime_p(value, 8);
    mpz_clear(value);
    return result;
}
