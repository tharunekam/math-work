// Translation-normalized subset counts for windows of length at most 101.
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { window_limit = 101, wheel_size = 11 };
static const unsigned wheel[wheel_size] = {11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47};
typedef __uint128_t Count;
typedef uint64_t Masks[wheel_size];

struct Candidates {
    unsigned count;
    unsigned offset[window_limit / 2];
    Masks residues[window_limit / 2];
};

static Count spans[window_limit / 2 + 2][window_limit];

// Each partial shape is recorded once, at its largest offset. A complete
// residue set at any remaining prime makes every extension contribute zero.
static void enumerate(const struct Candidates *candidates, unsigned first,
                      unsigned size, const Masks occupied) {
    for (unsigned site = first; site < candidates->count; ++site) {
        Masks joined;
        uint64_t ways = 1;
        for (unsigned row = 0; row < wheel_size; ++row) {
            joined[row] = occupied[row] | candidates->residues[site][row];
            ways *= wheel[row] - (unsigned)__builtin_popcountll(joined[row]);
        }
        if (ways == 0) continue;
        spans[size + 1][candidates->offset[site]] += ways;
        enumerate(candidates, site + 1, size + 1, joined);
    }
}

static void add_profile(unsigned r3, unsigned r5, unsigned r7) {
    struct Candidates candidates = {0};
    // Every shape includes zero. Its other offsets must avoid the chosen
    // classes at 2, 3, 5 and 7, so they are even and all these rows survive.
    for (unsigned x = 2; x < window_limit; x += 2) {
        if (x % 3 == r3 || x % 5 == r5 || x % 7 == r7) continue;
        unsigned site = candidates.count++;
        candidates.offset[site] = x;
        for (unsigned row = 0; row < wheel_size; ++row)
            candidates.residues[site][row] = UINT64_C(1) << (x % wheel[row]);
    }
    Masks occupied;
    uint64_t singleton_ways = 1;
    for (unsigned row = 0; row < wheel_size; ++row) {
        occupied[row] = 1;
        singleton_ways *= wheel[row] - 1;
    }
    spans[1][0] += singleton_ways;
    enumerate(&candidates, 0, 1, occupied);
}

static void print_count(Count value) {
    char digits[41];
    unsigned pos = sizeof(digits) - 1;
    digits[pos] = '\0';
    do {
        digits[--pos] = (char)('0' + value % 10);
        value /= 10;
    } while (value);
    puts(digits + pos);
}

int main(void) {
    for (unsigned r3 = 1; r3 < 3; ++r3)
        for (unsigned r5 = 1; r5 < 5; ++r5)
            for (unsigned r7 = 1; r7 < 7; ++r7)
                add_profile(r3, r5, r7);
    puts("size,diameter,small_wheel_phases");
    for (unsigned j = 1; j < window_limit / 2 + 2; ++j)
        for (unsigned d = 0; d < window_limit; ++d)
            if (spans[j][d] != 0) {
                printf("%u,%u,", j, d);
                print_count(spans[j][d]);
            }
    return EXIT_SUCCESS;
}
