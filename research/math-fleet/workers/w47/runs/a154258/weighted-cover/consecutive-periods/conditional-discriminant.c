#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <flint/fmpz.h>
#include <flint/fmpz_vec.h>
#include <flint/fmpz_mod.h>
#include <flint/fmpz_mod_poly.h>

/* Print 1 if every difference of the supplied distinct roots is a unit.
   Otherwise print a proper factor of the modulus. */
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    fmpz_t m, g, delta;
    fmpz_init(m); fmpz_init(g); fmpz_init(delta);
    if (fmpz_set_str(m, argv[1], 10) || fmpz_cmp_ui(m, 2) < 0) return 2;
    char line[2048];
    if (!fgets(line, sizeof(line), stdin)) return 2;
    char *end;
    long len = strtol(line, &end, 10);
    if (*end != '\n' || len < 1 || len > 15625) return 2;
    fmpz *xs = _fmpz_vec_init(len);
    fmpz *values = _fmpz_vec_init(len);
    for (long i = 0; i < len; ++i) {
        if (!fgets(line, sizeof(line), stdin)) return 2;
        line[strcspn(line, "\n")] = 0;
        if (fmpz_set_str(xs+i, line, 10) || fmpz_sgn(xs+i)<0 ||
            fmpz_cmp(xs+i,m)>=0 || (i && fmpz_cmp(xs+i-1,xs+i)>=0)) return 2;
    }
    fmpz_mod_ctx_t ctx;
    fmpz_mod_ctx_init(ctx, m);
    fmpz_mod_poly_t polynomial, derivative;
    fmpz_mod_poly_init(polynomial, ctx);
    fmpz_mod_poly_init(derivative, ctx);
    fmpz_mod_poly_product_roots_fmpz_vec(polynomial, xs, len, ctx);
    fmpz_mod_poly_derivative(derivative, polynomial, ctx);
    fmpz_mod_poly_evaluate_fmpz_vec_fast(values, derivative, xs, len, ctx);
    fmpz_one(g);
    for (long i = 0; i < len; ++i) {
        fmpz_gcd(g, values+i, m);
        if (fmpz_is_one(g)) continue;
        if (fmpz_cmp(g,m)==0) {
            for (long j = 0; j < len; ++j) {
                if (j==i) continue;
                fmpz_sub(delta, xs+i, xs+j);
                fmpz_gcd(g, delta, m);
                if (!fmpz_is_one(g)) break;
            }
            if (fmpz_is_one(g) || fmpz_cmp(g,m)>=0) return 3;
        }
        break;
    }
    fmpz_print(g); putchar('\n');
    fmpz_mod_poly_clear(derivative, ctx);
    fmpz_mod_poly_clear(polynomial, ctx);
    fmpz_mod_ctx_clear(ctx);
    _fmpz_vec_clear(values,len); _fmpz_vec_clear(xs,len);
    fmpz_clear(delta); fmpz_clear(g); fmpz_clear(m);
    flint_cleanup();
    return 0;
}
