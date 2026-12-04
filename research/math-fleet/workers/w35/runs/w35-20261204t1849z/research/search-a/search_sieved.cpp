#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

// Search arithmetic-progression candidates after removing those divisible by
// a prime <=10000. This is a search optimization, not a primality certificate.
using U = std::uint64_t;
using W = __uint128_t;

U power(U base, U exponent, U modulus) {
  U acc = 1;
  for (; exponent; exponent >>= 1) {
    if (exponent & 1) acc = W(acc) * base % modulus;
    base = W(base) * base % modulus;
  }
  return acc;
}

int main(int argc, char** argv) {
  if (argc != 4) return 2;
  const U q = std::strtoull(argv[1], nullptr, 10);
  const U start = std::strtoull(argv[2], nullptr, 10);
  const U stop = std::strtoull(argv[3], nullptr, 10);
  if (!(q == 7321 || q == 7561 || q == 7817 || q == 7841) ||
      start < 1 || start > stop || stop > 1000000000000ULL) return 2;
  std::vector<int> primes;
  std::vector<bool> composite(10001, false);
  for (int p = 2; p <= 10000; ++p) {
    if (composite[p]) continue;
    primes.push_back(p);
    if (p <= 100) for (int k=p*p; k<=10000; k+=p) composite[k]=true;
  }
  struct Rule { U p, inverse; };
  std::vector<Rule> rules;
  for (U p : primes) if ((12*q)%p) rules.push_back({p, power((12*q)%p,p-2,p)});
  const U residue = q % 3 == 1 ? 1 : 2;
  const U t0 = start + (residue + 3 - start % 3) % 3;
  if (t0 > stop) return 0;
  const U count = (stop-t0)/3+1;
  const U chunk = 1000000;
  U tested = 0;
  for (U j0 = 0; j0 < count; j0 += chunk) {
    const U length = std::min(chunk, count-j0);
    const U low = 4*q*(t0+3*j0)+1;
    std::vector<unsigned char> excluded(length, 0);
    for (const auto rule : rules) {
      const U shift = ((rule.p-low%rule.p)%rule.p)*rule.inverse%rule.p;
      for (U j = shift; j < length; j += rule.p)
        if (low+12*q*j != rule.p) excluded[j] = 1;
    }
    for (U j = 0; j < length; ++j) {
      if (excluded[j]) continue;
      const U t = t0+3*(j0+j), r=4*q*t+1;
      if (r%5 == 0) continue;
      ++tested;
      if (power(2,2*q,r) != r-1) continue;
      std::cout << "{\"event\":\"sieved_witness\",\"q\":" << q
        << ",\"r\":" << r << ",\"t\":" << t
        << ",\"tested\":" << tested << "}" << std::endl;
      return 0;
    }
    if (j0/chunk%25 == 24 || j0+length == count)
      std::cout << "{\"event\":\"sieved_progress\",\"q\":" << q
        << ",\"t_through\":" << t0+3*(j0+length-1)
        << ",\"tested\":" << tested << "}" << std::endl;
  }
  std::cout << "{\"event\":\"sieved_exhausted\",\"q\":" << q
    << ",\"t_start\":" << start << ",\"t_stop\":" << stop
    << ",\"tested\":" << tested << "}" << std::endl;
}
