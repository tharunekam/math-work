#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using W = unsigned __int128;

constexpr U first = 13014351736390810625ULL;
constexpr U last = 13041307102680982529ULL;
constexpr U step = 39936;
constexpr U count = (last - first) / step + 1;
constexpr unsigned segment = 1U << 19;
constexpr unsigned prime_limit = 8191;
static_assert((last - first) % step == 0 && count == 674964099815ULL);
static_assert(first % step == 13313 && last % step == 13313);

void require(bool valid, const char* message) {
  if (!valid) throw std::runtime_error(message);
}

U ordinary_power(U x, U e, U p) {
  U v = 1;
  while (e) {
    if (e & 1) v = static_cast<U>(W(v) * x % p);
    x = static_cast<U>(W(x) * x % p);
    e >>= 1;
  }
  return v;
}

struct Montgomery {
  U n, negative_inverse, one;
  explicit Montgomery(U modulus) : n(modulus) {
    require((n & 1023) == 1 && n != 1, "modulus needs the registered residue class");
    U inverse = 1;
    // Initial precision is ten bits. Three Newton steps give at least eighty.
    for (int i = 0; i < 3; ++i) inverse *= 2 - n * inverse;
    negative_inverse = 0 - inverse;
    one = (n >> 63) ? 0 - n : static_cast<U>((W(1) << 64) % n);
  }
  inline U multiply(U a, U b) const {
    const W t = W(a) * b;
    const U m = static_cast<U>(t) * negative_inverse;
    const W s = t + W(m) * n;
    const U high = s >> 64;
    // The sum can carry into bit 128. The unsigned subtraction returns
    // the reduced value (2^64 + high - n) in precisely that case.
    if (s < t) return high - n;
    return high >= n ? high - n : high;
  }
  inline U power3328() const {
    U x = one >= n - one ? one - (n - one) : one + one;
    for (int i = 0; i < 8; ++i) x = multiply(x, x);
    const U x2 = multiply(x, x);
    const U x4 = multiply(x2, x2);
    const U x8 = multiply(x4, x4);
    return multiply(multiply(x8, x4), x);
  }
};

std::vector<unsigned> primes() {
  std::vector<bool> composite(prime_limit + 1);
  std::vector<unsigned> out;
  for (unsigned p = 2; p <= prime_limit; ++p) {
    if (composite[p]) continue;
    for (unsigned j = p*p; j <= prime_limit; j += p) composite[j] = true;
    if (step % p != 0) out.push_back(p);
  }
  return out;
}

struct Filter { unsigned p, r, q; };
std::vector<Filter> filters(U start, const std::vector<unsigned>& ps) {
  std::vector<Filter> out;
  const U n = first + step * start;
  for (const auto p : ps) {
    const U unit = ordinary_power(step % p, p-2, p);
    const U unit4 = ordinary_power(4 * (step % p) % p, p-2, p);
    const U nr = n % p;
    const U nq = (4*nr+p-1) % p;
    out.push_back({p,static_cast<unsigned>((p-nr)*unit%p),
                     static_cast<unsigned>((p-nq)*unit4%p)});
  }
  return out;
}

void mark(std::vector<unsigned char>& skipped, unsigned len, std::vector<Filter>& fs) {
  std::fill(skipped.begin(), skipped.begin()+len, 0);
  for (auto& rule : fs) {
    unsigned i = rule.r;
    for (; i < len; i += rule.p) skipped[i] = 1;
    rule.r = i - len;
    i = rule.q;
    for (; i < len; i += rule.p) skipped[i] = 1;
    rule.q = i - len;
  }
}

void self_test(const std::vector<unsigned>& ps) {
  U random = 548157744793ULL;
  for (unsigned j = 0; j < 8192; ++j) {
    random = 6364136223846793005ULL*random + 1442695040888963407ULL;
    const U n = first + step*(random%count);
    Montgomery m(n);
    const U result = m.multiply(m.power3328(),1);
    require(result == ordinary_power(2,3328,n),"Montgomery power disagreement");
    require(n * m.negative_inverse == U(-1), "bad inverse");
  }
  for (U n : {13313ULL,39937ULL,1238926361552897ULL}) {
    Montgomery m(n);
    require(m.power3328()==n-m.one && ordinary_power(2,3328,n)==n-1,"positive control");
  }
  constexpr unsigned width=389;
  std::vector<unsigned char> skip(width);
  for (U start : {U(0),U(123456789),count-2*width}) {
    auto fs=filters(start,ps);
    for (unsigned block=0;block<2;++block) {
      mark(skip,width,fs);
      for (unsigned i=0;i<width;++i) {
        const U r=first+step*(start+block*width+i);
        const bool exact=std::any_of(ps.begin(),ps.end(),[r](unsigned p) {
          return r%p==0 || (4*(r%p)+p-1)%p==0;
        });
        require(bool(skip[i])==exact,"sieve disagrees with direct trial");
      }
    }
  }
}

struct Receipt { U survivors=0, residueSum=0; std::vector<U> matches; };
Receipt scan(U lo,U hi,const std::vector<unsigned>& ps) {
  require(lo<=hi && hi<=count,"invalid half-open interval");
  auto fs=filters(lo,ps);
  std::vector<unsigned char> skip(segment);
  Receipt out;
  for (U block=lo;block<hi;block+=segment) {
    const unsigned len=static_cast<unsigned>(std::min<U>(hi-block,segment));
    mark(skip,len,fs);
    for (unsigned j=0;j<len;++j) {
      if (skip[j]) continue;
      const U n=first+step*(block+j);
      const Montgomery m(n);
      const U y=m.power3328();
      ++out.survivors;
      out.residueSum+=y;
      if (y==n-m.one) out.matches.push_back(n);
    }
  }
  return out;
}

int main(int argc,char** argv) {
  try {
    require(argc==3,"use half-open start and stop indices");
    const U lo=std::stoull(argv[1]),hi=std::stoull(argv[2]);
    const auto ps=primes();
    self_test(ps);
    const auto pilot=scan(0,50000,ps);
    require(pilot.survivors==1771ULL && pilot.residueSum==1340031152852756762ULL,"independent ordinary-modulus pilot mismatch");
    const auto out=scan(lo,hi,ps);
    std::cout<<"{\"first\":\""<<first<<"\",\"last\":\""<<last<<"\",\"stride\":"<<step
             <<",\"candidate_count\":"<<count<<",\"lo\":"<<lo<<",\"hi\":"<<hi
             <<",\"prime_limit\":"<<prime_limit<<",\"sieve_primes\":"<<ps.size()
             <<",\"survivors\":"<<out.survivors<<",\"montgomery_residue_sum_mod_2_64\":\""<<out.residueSum
             <<"\",\"matches\":[";
    for (std::size_t j=0;j<out.matches.size();++j) std::cout<<(j?",\"":"\"")<<out.matches[j]<<"\"";
    std::cout<<"]}\n";
    return 0;
  } catch (const std::exception& e) { std::cerr<<e.what()<<'\n'; return 1; }
}
