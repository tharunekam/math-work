// Independent linear recurrence for the 1,336 second-stage primes.
// Reads the hexadecimal trace exported by lucas-plus --export-stage1.
#include <gmpxx.h>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>

bool prime_index(unsigned n) {
    if (n < 2) return false;
    for (unsigned d=2; d <= n/d; ++d)
        if (n%d == 0) return false;
    return true;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::ifstream file(argv[1]);
    std::string token, extra;
    mpz_class x, n;
    if (!(file >> token) || (file >> extra) || x.set_str(token,16) != 0) return 2;
    mpz_ui_pow_ui(n.get_mpz_t(),53,262144);
    n=(n+1)/2;
    if (x < 0 || x >= n || mpz_fdiv_ui(x.get_mpz_t(),1000000007) != 360706173)
        throw std::runtime_error("stage-one trace mismatch");
    mpz_class prev=2, curr=x, next, product=1, g;
    unsigned count=0;
    for (unsigned k=2; k<=16381; ++k) {
        next=x*curr-prev;
        mpz_mod(next.get_mpz_t(),next.get_mpz_t(),n.get_mpz_t());
        prev.swap(curr);
        curr.swap(next);
        if (k <= 4096 || !prime_index(k)) continue;
        ++count;
        product *= curr-2;
        mpz_mod(product.get_mpz_t(),product.get_mpz_t(),n.get_mpz_t());
        if (count%64 == 0 || k==16381) {
            mpz_gcd(g.get_mpz_t(),product.get_mpz_t(),n.get_mpz_t());
            std::cout << "checked=" << count << " last_prime=" << k << " gcd="
                      << (g==n ? "whole_modulus" : g.get_str(16)) << std::endl;
            if (g != 1) return 1;
            product=1;
        }
    }
    return count==1336 ? 0 : 3;
}
