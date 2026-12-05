// Count how many length-X windows contain exactly k units of the X-primorial.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { max_sites = 18, prime_count = 15 };
static const int primes[prime_count] = {7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61};
typedef __int128_t Integer;
typedef uint64_t Residues[prime_count];
typedef Integer Counts[max_sites + 1];

struct Profile {
    unsigned prime_count_used;
    unsigned site_count;
    Residues sites[max_sites];
};

static void print_count(Integer value) {
    char digits[41];
    unsigned end = sizeof(digits) - 1;
    digits[end] = '\0';
    do {
        digits[--end] = (char)('0' + value % 10);
        value /= 10;
    } while (value);
    puts(digits + end);
}

// For each subset of surviving sites, count choices of the remaining prime
// residues which leave every site in the subset untouched.
static void moments(const struct Profile *profile, unsigned index, unsigned size,
                    const Residues forbidden, Counts total) {
    if (index == profile->site_count) {
        Integer ways = 1;
        for (unsigned i = 0; i < profile->prime_count_used; ++i)
            ways *= primes[i] - __builtin_popcountll(forbidden[i]);
        total[size] += ways;
        return;
    }
    moments(profile, index + 1, size, forbidden, total);
    Residues joined = {0};
    for (unsigned i = 0; i < profile->prime_count_used; ++i)
        joined[i] = forbidden[i] | profile->sites[index][i];
    moments(profile, index + 1, size + 1, joined, total);
}

static void add_profile(int x, int a, int b, int c, Counts total) {
    struct Profile profile = {0};
    while (profile.prime_count_used < prime_count && primes[profile.prime_count_used] <= x)
        ++profile.prime_count_used;
    for (int n = 1; n <= x; ++n) {
        if (n % 2 == a || n % 3 == b || n % 5 == c) continue;
        if (profile.site_count >= max_sites) {
            fputs("initial survivor bound exceeded\n", stderr);
            exit(EXIT_FAILURE);
        }
        for (unsigned i = 0; i < profile.prime_count_used; ++i)
            profile.sites[profile.site_count][i] = UINT64_C(1) << (n % primes[i]);
        ++profile.site_count;
    }
    const Residues empty = {0};
    moments(&profile, 0, 0, empty, total);
}

int main(void) {
    unsigned choose[max_sites + 1][max_sites + 1] = {0};
    for (int n = 0; n <= max_sites; ++n) {
        choose[n][0] = choose[n][n] = 1;
        for (int k = 1; k < n; ++k)
            choose[n][k] = choose[n - 1][k - 1] + choose[n - 1][k];
    }
    puts("cutoff,units,starts");
    for (int x = 5; x <= 66; ++x) {
        Counts total = {0}, bins = {0};
        for (int a = 0; a < 2; ++a)
            for (int b = 0; b < 3; ++b)
                for (int c = 0; c < 5; ++c)
                    add_profile(x, a, b, c, total);
        for (int k = max_sites; k >= 0; --k) {
            bins[k] = total[k];
            for (int j = k + 1; j <= max_sites; ++j)
                bins[k] -= choose[j][k] * bins[j];
            if (bins[k] < 0) {
                fputs("inconsistent binomial moments\n", stderr);
                return EXIT_FAILURE;
            }
        }
        for (int k = 0; k <= max_sites; ++k) {
            if (bins[k] == 0) continue;
            printf("%d,%d,", x, k);
            print_count(bins[k]);
        }
    }
    return EXIT_SUCCESS;
}
