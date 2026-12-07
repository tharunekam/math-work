#include <gmp.h>
#include <limits.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

_Static_assert(sizeof(unsigned long) == 8, "requires a 64-bit GMP word");

static unsigned long term(unsigned long stride, unsigned long index, int sign) {
    return sign < 0 ? stride * index - 1 : stride * index + 1;
}

/* The balanced product avoids repeated multiplication of a long integer by one word. */
static void block_product(mpz_t out, unsigned long stride, int sign,
                          unsigned long lo, unsigned long hi) {
    if (hi - lo < 20) {
        mpz_set_ui(out, 1);
        for (unsigned long i = lo; i <= hi; ++i)
            mpz_mul_ui(out, out, term(stride, i, sign));
        return;
    }
    unsigned long mid = lo + (hi - lo) / 2;
    mpz_t right;
    mpz_init(right);
    block_product(out, stride, sign, lo, mid);
    block_product(right, stride, sign, mid + 1, hi);
    mpz_mul(out, out, right);
    mpz_clear(right);
}

static int scan(const mpz_t residual, unsigned long h, unsigned long cutoff,
                unsigned long block_size, int sign) {
    const unsigned long stride = sign < 0 ? h : 2 * h;
    const unsigned long count = sign < 0 ? (cutoff + 1) / stride : (cutoff - 1) / stride;
    mpz_t accumulated, block, g;
    mpz_inits(accumulated, block, g, NULL);
    mpz_set_ui(accumulated, 1);
    for (unsigned long lo = 1; lo <= count; ) {
        const unsigned long hi = count - lo + 1 < block_size ? count : lo + block_size - 1;
        block_product(block, stride, sign, lo, hi);
        mpz_mod(block, block, residual);

        mpz_mul(accumulated, accumulated, block);
        mpz_mod(accumulated, accumulated, residual);
        lo = hi + 1;
    }
    mpz_gcd(g, accumulated, residual);
    if (mpz_cmp_ui(g, 1)) {
        for (unsigned long lo = 1; lo <= count; ) {
            const unsigned long hi = count-lo+1<block_size ? count : lo+block_size-1;
            block_product(block,stride,sign,lo,hi);
            mpz_gcd(g,block,residual);
            if (mpz_cmp_ui(g,1)) {
                for (unsigned long j=lo;j<=hi;++j) {
                    unsigned long n=term(stride,j,sign);
                    unsigned long factor=mpz_gcd_ui(g,residual,n);
                    if(factor>1)printf("hit %d %lu %lu %lu\n",sign,j,n,factor);
                }
            }
            lo=hi+1;
        }
        mpz_gcd(g,accumulated,residual);
    }
    gmp_printf("progression %d %lu %lu %Zd %Zd\n", sign, count, cutoff, accumulated, g);
    int coprime = mpz_cmp_ui(g, 1) == 0;
    mpz_clears(accumulated, block, g, NULL);
    return coprime;
}

int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) return 2;
    unsigned long h = strtoul(argv[1], NULL, 10);
    unsigned long multiplier = strtoul(argv[2], NULL, 10);
    unsigned long block_size = argc == 5 ? strtoul(argv[4], NULL, 10) : 256;
    mpz_t residual;
    mpz_init(residual);
    if (h < 2 || multiplier < 2 || h > (ULONG_MAX/2-1)/multiplier ||
        block_size < 1 || block_size > 65536 || mpz_set_str(residual, argv[3], 10) ||
        mpz_cmp_ui(residual, 2) < 0) return 2;
    unsigned long cutoff = h * multiplier;
    int negative = scan(residual, h, cutoff, block_size, -1);
    int positive = scan(residual, h, cutoff, block_size, 1);
    mpz_clear(residual);
    puts(negative && positive ? "coprime" : "factor_found");
    return 0;
}
