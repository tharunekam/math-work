#include <gmpxx.h>
#include <iostream>
void direct(unsigned first, unsigned last, const mpz_class& u) {
    mpz_class product=1, term, g;
    unsigned n=0, begin=first;
    for (unsigned c=first;c<=last;c+=4) {
        mpz_ui_pow_ui(term.get_mpz_t(),2*c,1572864);
        --term;
        mpz_mod(term.get_mpz_t(),term.get_mpz_t(),u.get_mpz_t());
        product=product*term%u;
        if (++n==8 || c==last) {
            mpz_gcd(g.get_mpz_t(),product.get_mpz_t(),u.get_mpz_t());
            std::cout << begin << " " << c << " " << n << " "
                      << mpz_fdiv_ui(product.get_mpz_t(),1000000007) << " " << g.get_str(16) << std::endl;
            if (g!=1) for (unsigned k=begin;k<=c;k+=4) {
                mpz_ui_pow_ui(term.get_mpz_t(),2*k,1572864); --term;
                mpz_gcd(g.get_mpz_t(),term.get_mpz_t(),u.get_mpz_t());
                if (g!=1) std::cout << "independent_hit=" << k << " " << g.get_str(16) << std::endl;
            }
            begin=c+4; n=0; product=1;
        }
    }
}
int main() {
    mpz_class u; mpz_ui_pow_ui(u.get_mpz_t(),53,786432); ++u;
    direct(1,257,u); direct(261,1025,u);
}
