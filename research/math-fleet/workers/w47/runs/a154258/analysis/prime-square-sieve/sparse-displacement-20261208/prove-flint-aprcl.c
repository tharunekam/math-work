/* Deterministic APRCL primality decisions. Compile against libflint with -lflint. */
#include <flint/aprcl.h>
#include <flint/flint.h>
#include <flint/fmpz.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

int main(int argc, char **argv) {
    if (argc != 3) return 2;
    const char *decimal = argv[1];
    if (*decimal == '\0' || strspn(decimal, "0123456789") != strlen(decimal)) return 2;
    int threads = atoi(argv[2]);
    if (threads < 1 || threads > 32) return 2;
    flint_set_num_threads(threads);
    fmpz_t n;
    fmpz_init(n);
    fmpz_set_ui(n, 91);
    if (aprcl_is_prime(n) != 0) return 3;
    fmpz_set_ui(n, 101);
    if (aprcl_is_prime(n) != 1) return 3;
    if (fmpz_set_str(n, decimal, 10) != 0 || fmpz_cmp_ui(n, 3) < 0) return 2;
    time_t start = time(NULL);
    printf("APRCL start, decimal_digits=%zu, threads=%d\n", strlen(decimal), threads);
    fflush(stdout);
    int verdict = aprcl_is_prime(n);
    printf("APRCL proved_prime=%d, elapsed_seconds=%lld, decimal=%s\n",
           verdict, (long long)(time(NULL) - start), decimal);
    fmpz_clear(n);
    flint_cleanup();
    return verdict == 1 ? 0 : 1;
}
