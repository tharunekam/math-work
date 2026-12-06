#include <gmpxx.h>
#include <iostream>
int main() {
  int k, e;
  mpz_class M, b0;
  while (std::cin >> k >> e >> M >> b0) {
    const mpz_class two = mpz_class(1) << e;
    bool found = false;
    for (unsigned int j = 0; !found; ++j) {
      mpz_class b = b0 + 2 * j * M;
      if (b >= two) return 2;
      mpz_class p = b * two + 1;
      if (!mpz_probab_prime_p(p.get_mpz_t(), 12)) continue;
      mpz_class half = (p-1)/2;
      for (unsigned long a=2; a<500; ++a) {
        mpz_class base=a, z;
        mpz_powm(z.get_mpz_t(),base.get_mpz_t(),half.get_mpz_t(),p.get_mpz_t());
        if (z == p-1) {
          std::cout << k << " " << j << " " << a << " " << b << " " << p << std::endl;
          found=true; break;
        }
      }
    }
  }
}
