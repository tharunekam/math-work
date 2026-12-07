#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

// A direct trial-division replay, independent of the Lucas generator in the trace.
using U = std::uint64_t;

struct Witness {
  U m, k, l, p, generator;
};

U checked_multiply(U a, U b) {
  if (b && a > UINT64_MAX / b) throw std::runtime_error("overflow");
  return a*b;
}

int main(int argc, char** argv) {
  if (argc != 3) throw std::runtime_error("usage: trial bound trace.csv");
  const U bound = std::stoull(argv[1]);
  std::ifstream input(argv[2]);
  if (!input) throw std::runtime_error("could not open trace");
  std::vector<Witness> rows;
  U max_prime = 0;
  U expected = 1;
  Witness w{};
  char a,b,c,d;
  while (input >> w.m >> a >> w.k >> b >> w.l >> c >> w.p >> d >> w.generator) {
    if (a!=',' || b!=',' || c!=',' || d!=',' || w.m!=expected || w.m>bound)
      throw std::runtime_error("incorrect trace coverage");
    U term=w.m;
    for (U k=0;k<w.k;++k) term=checked_multiply(term,2);
    for (U l=0;l<w.l;++l) term=checked_multiply(term,3);
    if (term==UINT64_MAX || term+1!=w.p || w.p<2) throw std::runtime_error("incorrect expression");
    max_prime=std::max(max_prime,w.p); rows.push_back(w);
    do {++expected;} while (expected<=bound && std::gcd(expected,U(6))!=1);
  }
  if (!input.eof() || expected<=bound) throw std::runtime_error("incomplete trace");
  U limit=0;
  while ((limit+1)<=max_prime/(limit+1)) ++limit;
  std::vector<bool> prime(limit+1,true);
  std::vector<U> divisors;
  for (U p=2;p<=limit;++p) {
    if (!prime[p]) continue;
    divisors.push_back(p);
    if (p<=limit/p) for (U n=p*p;n<=limit;n+=p) prime[n]=false;
  }
  for (const auto& row: rows) {
    for (U p:divisors) {
      if (p>row.p/p) break;
      if (row.p%p==0) throw std::runtime_error("composite witness");
    }
  }
  std::cout<<"checked "<<rows.size()<<" admissible multipliers through "<<bound
           <<"; largest verified prime "<<max_prime<<"\n";
}
