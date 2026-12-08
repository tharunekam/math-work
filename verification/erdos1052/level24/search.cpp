#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using U64 = std::uint64_t;
using U32 = std::uint32_t;

constexpr U64 stride = U64{1} << 25;
constexpr U64 seedExponent = U64{1} << 24;

static U64 number(const char *s) {
    const std::string value(s);
    if (value.empty() || value.find_first_not_of("0123456789") != std::string::npos)
        throw std::invalid_argument("expected an unsigned decimal integer");
    return std::stoull(value);
}

static U64 squareRoot(U64 n) {
    U64 r = static_cast<U64>(std::sqrt(static_cast<long double>(n)));
    while (r + 1 <= n / (r + 1)) ++r;
    while (r > n / r) --r;
    return r;
}

static U64 mulMod(U64 a, U64 b, U64 q) {
    return static_cast<U64>((static_cast<__uint128_t>(a) * b) % q);
}

static U64 powerMod(U64 a, U64 e, U64 q) {
    U64 y = 1;
    while (e) {
        if (e & 1) y = mulMod(y, a, q);
        e >>= 1;
        if (e) a = mulMod(a, a, q);
    }
    return y;
}

// Newton iteration doubles the number of correct low bits of the inverse.
static U32 inverseOdd(U32 p) {
    U32 t = 1;
    for (int i = 0; i < 5; ++i) t *= U32{2} - p * t;
    return t;
}

static bool oddPrime(U64 n) {
    if (n < 3 || n % 2 == 0) return false;
    for (U64 i = 3; i <= n / i; i += 2)
        if (n % i == 0) return false;
    return true;
}

static void scan(U64 first, U64 last, const std::vector<U64>& ds) {
    if (!first || first > last || last > (std::numeric_limits<U64>::max() - 1) / stride)
        throw std::invalid_argument("invalid j interval");
    const U64 limit = squareRoot(1 + stride * last);
    std::vector<bool> smallComposite(limit + 1, false);
    std::vector<bool> composite(last - first + 1, false);
    for (U64 p = 3; p <= limit; p += 2) {
        if (smallComposite[p]) continue;
        if (p <= limit / p)
            for (U64 m = p*p; m <= limit; m += 2*p) smallComposite[m] = true;
        // Write q=p*t, where t is p's inverse modulo 2^25. This
        // gives the first nonnegative j modulo p with p | (2^25*j+1).
        const U64 t = inverseOdd(static_cast<U32>(p)) & (stride - 1);
        const U64 residue = (p*t - 1) / stride;
        const U64 delta = (residue + p - (first % p)) % p;
        for (U64 j = first + delta; j <= last; j += p)
            if (1 + stride*j != p) composite[j - first] = true;
    }
    std::cout << "j_min " << first << "\nj_max " << last
              << "\nq_min " << 1 + stride*first << "\nq_max " << 1 + stride*last
              << "\ntrial_prime_limit " << limit << "\ncofactors";
    for (U64 d : ds) std::cout << ' ' << d;
    std::cout << '\n';
    U64 primes = 0, hits = 0;
    for (U64 j = first; j <= last; ++j) {
        if (composite[j - first]) continue;
        ++primes;
        const U64 q = 1 + stride*j;
        U64 x = 53;
        for (int k = 0; k < 24; ++k) x = mulMod(x, x, q);
        for (U64 d : ds) {
            // With d an odd prime, x^d = -1 and x != -1 force
            // ord_q(x)=2d. As x=53^(2^24), x^(2j)=1, so d | j.
            if (x != q-1 && (d == 1 || j % d != 0 || powerMod(x, d, q) != q-1))
                continue;
            if (powerMod(53, seedExponent*d, q) != q-1)
                throw std::logic_error("modular witness failed the direct exponent check");
            std::cout << "hit " << d << ' ' << j << ' ' << q << '\n' << std::flush;
            ++hits;
        }
    }
    std::cout << "prime_candidates " << primes << "\nhits " << hits << '\n';
}

int main(int argc, char **argv) {
    try {
        if (argc < 4) throw std::invalid_argument("usage: search FIRST_J LAST_J D [D ...]");
        std::vector<U64> ds;
        for (int i = 3; i < argc; ++i) {
            const U64 d = number(argv[i]);
            if (d > 125 || (d != 1 && !oddPrime(d)) || (!ds.empty() && ds.back() >= d))
                throw std::invalid_argument("D must be distinct and increasing: 1 or odd primes up to 125");
            ds.push_back(d);
        }
        scan(number(argv[1]), number(argv[2]), ds);
    } catch (const std::exception& e) {
        std::cerr << e.what() << '\n';
        return 1;
    }
}
