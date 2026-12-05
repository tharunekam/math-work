// Exact lower bounds for the open H4 inequality. Every summand is from a real
// divisor q of n. No bound for unexamined cofactors is assumed.
#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using U64 = std::uint64_t;
using U128 = __uint128_t;

static U64 positive_arg(const char* value) {
  U64 n = 0;
  const std::string str(value);
  const auto result = std::from_chars(str.data(), str.data() + str.size(), n);
  if (result.ec != std::errc{} || result.ptr != str.data() + str.size() || !n)
    throw std::invalid_argument("expected a positive integer");
  return n;
}
static std::string decimal(U128 n) {
  std::string s;
  do { s.push_back('0' + n % 10); n /= 10; } while (n);
  std::reverse(s.begin(), s.end());
  return s;
}
static U128 power(U64 base, unsigned e) {
  U128 v = 1;
  while (e--) v *= base;
  return v;
}
static std::array<unsigned, 10000> four_digits;
static std::array<unsigned, 10000> leading_digits;
static void build_digit_tables() {
  leading_digits[0] = 1;
  for (unsigned v = 1; v < 10000; ++v)
    leading_digits[v] = (v % 10) * leading_digits[v / 10];
  for (unsigned v = 1000; v < 10000; ++v) four_digits[v] = leading_digits[v];
}
template<class T> static U128 product(T v) {
  U128 value = 1;
  while (v >= 10000 && value) {
    value *= four_digits[unsigned(v % 10000)];
    v /= 10000;
  }
  return value * leading_digits[unsigned(v < 10000 ? v : 0)];
}
struct Record { U128 n; U128 sum; unsigned mantissa; unsigned offset; };
template<class T> static int sweep(unsigned K, unsigned digits, unsigned offsets, unsigned max_q) {
  const unsigned low = unsigned(power(10, digits-1)), high = unsigned(power(10,digits));
  const T decade = T(power(10,K)), stride = T(power(10,K-digits));
  if (stride <= offsets) throw std::invalid_argument("overlapping prefix blocks");
  const U128 scale = power(9,K);
  if (scale > std::numeric_limits<U128>::max()/max_q)
    throw std::invalid_argument("uncertified accumulator range");
  const U128 admissible = 3757*scale/3000;
  std::vector<U128> sums(offsets+1);
  std::vector<Record> best;
  U64 candidates = 0, terms = 0, violations = 0;
  for (unsigned a=low+1; a<=high; ++a) {
    std::fill(sums.begin(), sums.end(), 0);
    const T center = T(a)*stride;
    for (unsigned q=1; q<=max_q; ++q) {
      // q divides center-b exactly when b = center modulo q.
      unsigned first = unsigned(center % q);
      if (!first) first=q;
      for (unsigned b=first; b<=offsets; b+=q) {
        sums[b] += product((center-b)/q);
        ++terms;
      }
    }
    for (unsigned b=1;b<=offsets;++b) {
      const T n=center-b;
      if (n>=decade-2 || n<decade/10) continue;
      ++candidates;
      const U128 sum=sums[b];
      if (sum>admissible) ++violations;
      if (best.size()<20 || sum>best.back().sum) {
        best.push_back({n,sum,a,b});
        std::sort(best.begin(),best.end(),[](const Record& i,const Record& j){
          return i.sum!=j.sum?i.sum>j.sum:i.n<j.n;
        });
        if (best.size()>20) best.pop_back();
      }
    }
  }
  std::cout<<"K="<<K<<" prefix_digits="<<digits<<" offsets="<<offsets<<" max_q="<<max_q
           <<" inputs="<<candidates<<" pairs="<<terms<<" violations="<<violations
           <<" scale="<<decimal(scale)<<"\n";
  for (const auto& r:best)
    std::cout<<decimal(r.n)<<" "<<decimal(r.sum)<<" "<<r.mantissa<<" "<<r.offset<<"\n";
  return violations ? 3 : 0;
}
int main(int argc, char** argv) {
  if(argc!=5) throw std::invalid_argument("usage: program K prefix_digits offsets max_q");
  const auto K=positive_arg(argv[1]),digits=positive_arg(argv[2]),B=positive_arg(argv[3]),Q=positive_arg(argv[4]);
  if (K<18||K>31||digits>K||digits>4||B>1000000||Q>=1000000000)
    throw std::invalid_argument("arguments outside the exact arithmetic limits");
  build_digit_tables();
  if(K<=19) return sweep<U64>(K,digits,B,Q);
  return sweep<U128>(K,digits,B,Q);
}
