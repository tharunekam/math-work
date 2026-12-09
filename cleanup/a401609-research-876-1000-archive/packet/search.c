#define _POSIX_C_SOURCE 200809L
#include <errno.h>
#include <gmp.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

enum { FIRST_INDEX = 876, MAX_INDEX = 1000, SIEVE_BOUND = 8000 };
static bool composite[SIEVE_BOUND + 1];
static bool nonsquarefree[SIEVE_BOUND + 1];
static unsigned primes[MAX_INDEX + 1];

static double now(void) {
    struct timespec t;
    if (clock_gettime(CLOCK_MONOTONIC, &t) != 0) abort();
    return (double)t.tv_sec + (double)t.tv_nsec / 1e9;
}

static int read_index(const char *s) {
    char *end;
    errno = 0;
    long v = strtol(s, &end, 10);
    return errno || *s == '\0' || *end || v < FIRST_INDEX || v > MAX_INDEX ? -1 : (int)v;
}

int main(int argc, char **argv) {
    if (argc != 3) {
        fputs("Usage: search first-index last-index (876..1000)\n", stderr);
        return 2;
    }
    int first = read_index(argv[1]), last = read_index(argv[2]);
    if (first < 0 || last < first) return 2;
    unsigned count = 0;
    for (unsigned k = 2; k <= SIEVE_BOUND; ++k) {
        if (composite[k]) continue;
        if (count < MAX_INDEX) primes[++count] = k;
        for (unsigned j = k*k; j <= SIEVE_BOUND; j += k) composite[j] = true;
        for (unsigned j = k*k; j <= SIEVE_BOUND; j += k*k) nonsquarefree[j] = true;
    }
    if (count != MAX_INDEX || primes[MAX_INDEX] != 7919) return 1;
    mpz_t primorial, q;
    mpz_inits(primorial, q, NULL);
    mpz_set_ui(primorial, 1);
    for (int n = 1; n <= last; ++n) {
        unsigned p = primes[n];
        mpz_mul_ui(primorial, primorial, p);
        if (n < first) continue;
        double start = now();
        unsigned d, tested = 0;
        for (d = 1; d < p; ++d) {
            if (nonsquarefree[d]) continue;
            // Every prime factor of the squarefree d is below p, so d divides P_n.
            mpz_divexact_ui(q, primorial, d);
            mpz_sub_ui(q, q, d);
            ++tested;
            int status = mpz_probab_prime_p(q, 24);
            if (status) {
                printf("%d,%u,%u,%u,%zu,%d,%.6f\n", n, p, d, tested,
                       mpz_sizeinbase(q, 2), status, now() - start);
                if (fflush(stdout) == EOF || ferror(stdout)) {
                    perror("writing result");
                    return 4;
                }
                break;
            }
        }
        if (d == p) {
            fprintf(stderr, "NO_HIT n=%d eligible=%u; explicit compositeness certificates needed\n", n, tested);
            return 3;
        }
    }
    mpz_clears(primorial, q, NULL);
    return 0;
}
