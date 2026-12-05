/* Binary Frobenius on F2[X]/(f), evaluated with a two-bit linear-map table. */
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

typedef struct {
    size_t degree;
    size_t words;
    uint64_t *table;
} frobenius_table;

static void mul_x(uint64_t *v, const uint64_t *modulus, size_t degree, size_t words) {
    const uint64_t carry = (v[(degree - 1) / 64] >> ((degree - 1) % 64)) & 1u;
    uint64_t previous = 0;
    for (size_t w = 0; w < words; ++w) {
        const uint64_t current = v[w];
        v[w] = (current << 1) | previous;
        previous = current >> 63;
        if (carry) v[w] ^= modulus[w];
    }
    if (degree % 64) v[words - 1] &= (UINT64_C(1) << (degree % 64)) - 1;
}

frobenius_table *new_table(const uint64_t *modulus, size_t degree) {
    frobenius_table *ctx = calloc(1, sizeof(*ctx));
    if (!ctx) return NULL;
    ctx->degree = degree;
    const size_t words = ctx->words = (degree + 63) / 64;
    const size_t groups = (degree + 1) / 2;
    ctx->table = calloc(3 * groups * words, sizeof(uint64_t));
    uint64_t *power = calloc(words, sizeof(uint64_t));
    if (!power || !ctx->table) { free(power); free(ctx->table); free(ctx); return NULL; }
    power[0] = 1;
    for (size_t j = 0; j < groups; ++j) {
        uint64_t *rows = ctx->table + 3*j*words;
        memcpy(rows, power, words*sizeof(uint64_t));
        mul_x(power,modulus,degree,words); mul_x(power,modulus,degree,words);
        memcpy(rows+words,power,words*sizeof(uint64_t));
        for (size_t w=0; w<words; ++w) rows[2*words+w] = rows[w]^rows[words+w];
        mul_x(power,modulus,degree,words); mul_x(power,modulus,degree,words);
    }
    free(power);
    return ctx;
}

void apply_table(const frobenius_table *ctx, const uint64_t *in, uint64_t *out) {
    const size_t words=ctx->words, groups=(ctx->degree+1)/2;
    memset(out,0,words*sizeof(uint64_t));
    for (size_t j=0; j<groups; ++j) {
        const unsigned v=(in[j/32]>>(2*(j%32)))&3u;
        if (!v) continue;
        const uint64_t *row=ctx->table+(3*j+v-1)*words;
        for (size_t w=0; w<words; ++w) out[w] ^= row[w];
    }
}

void free_table(frobenius_table *ctx) {
    free(ctx->table);
    free(ctx);
}
