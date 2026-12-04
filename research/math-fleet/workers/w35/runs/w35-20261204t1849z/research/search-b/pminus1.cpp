// Pollard p-1 discovery only. Every reported factor must be independently
// checked against the original requested modular certificate conditions.
#include <gmp.h>
#include <chrono>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

int main(int argc, char **argv) {
  if (argc != 6) return 2;
  unsigned long q = std::stoul(argv[1]);
  unsigned long bound1 = std::stoul(argv[3]);
  unsigned long bound2 = std::stoul(argv[4]);
  unsigned long base = std::stoul(argv[5]);
  std::ifstream input(argv[2]);
  std::string decimal;
  input >> decimal;
  if (!input || bound1 < 2 || bound2 < bound1) return 2;
  std::vector<bool> composite(bound2 + 1, false);
  std::vector<unsigned long> primes;
  for (unsigned long p = 2; p <= bound2; ++p) {
    if (composite[p]) continue;
    primes.push_back(p);
    if (p <= bound2 / p)
      for (unsigned long j = p * p; j <= bound2; j += p) composite[j] = true;
  }
  mpz_t n, exponent, a, x, y, product, factor, tmp;
  mpz_inits(n, exponent, a, x, y, product, factor, tmp, nullptr);
  if (mpz_set_str(n, decimal.c_str(), 10) != 0) return 2;
  mpz_set_ui(exponent, 4 * q);
  for (auto p : primes) {
    if (p > bound1) break;
    unsigned long power = p;
    while (power <= bound1 / p) power *= p;
    mpz_mul_ui(exponent, exponent, power);
  }
  auto began = std::chrono::steady_clock::now();
  auto elapsed = [&]() {
    return std::chrono::duration<double>(std::chrono::steady_clock::now() - began).count();
  };
  auto emit_factor = [&](const char *stage, unsigned long p) {
    char *s = mpz_get_str(nullptr, 10, factor);
    std::cout << "{\"event\":\"factor\",\"q\":" << q
      << ",\"stage\":\"" << stage << "\",\"p\":" << p
      << ",\"factor\":\"" << s << "\",\"elapsed_seconds\":" << elapsed() << "}" << std::endl;
    free(s);
  };
  std::cout << "{\"event\":\"start\",\"q\":" << q
    << ",\"digits\":" << decimal.size() << ",\"bound1\":" << bound1
    << ",\"bound2\":" << bound2 << ",\"base\":" << base << "}" << std::endl;
  mpz_set_ui(a, base);
  mpz_powm(x, a, exponent, n);
  mpz_sub_ui(tmp, x, 1);
  mpz_gcd(factor, tmp, n);
  if (mpz_cmp_ui(factor, 1) > 0) {
    emit_factor("one", bound1);
    return 0;
  }
  std::cout << "{\"event\":\"stage_one_no_factor\",\"q\":" << q
    << ",\"elapsed_seconds\":" << elapsed() << "}" << std::endl;
  unsigned long previous = 0, batch = 0;
  mpz_set_ui(y, 1);
  mpz_set_ui(product, 1);
  for (auto p : primes) {
    if (p <= bound1) continue;
    mpz_powm_ui(tmp, x, p - previous, n);
    mpz_mul(y, y, tmp);
    mpz_mod(y, y, n);
    previous = p;
    mpz_sub_ui(tmp, y, 1);
    mpz_mul(product, product, tmp);
    mpz_mod(product, product, n);
    if (++batch % 128 != 0 && p != primes.back()) continue;
    mpz_gcd(factor, product, n);
    if (mpz_cmp_ui(factor, 1) > 0) {
      emit_factor("two", p);
      return 0;
    }
    mpz_set_ui(product, 1);
    if (batch % 4096 == 0)
      std::cout << "{\"event\":\"checkpoint\",\"q\":" << q << ",\"p\":" << p
        << ",\"elapsed_seconds\":" << elapsed() << "}" << std::endl;
  }
  std::cout << "{\"event\":\"finish_no_factor\",\"q\":" << q
    << ",\"elapsed_seconds\":" << elapsed() << "}" << std::endl;
  mpz_clears(n, exponent, a, x, y, product, factor, tmp, nullptr);
}
