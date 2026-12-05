#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;
constexpr U base = 970157363036161ULL;

U power(U a, U exponent, U modulus) {
    U out = 1;
    a %= modulus;
    while (exponent > 0) {
        if (exponent & 1) out = W(out) * a % modulus;
        exponent >>= 1;
        if (exponent != 0) a = W(a) * a % modulus;
    }
    return out;
}

int main(int argc, char **argv) {
    if (argc != 5) return 2;
    U k = std::stoull(argv[1]), d = std::stoull(argv[2]);
    U begin = std::stoull(argv[3]), end = std::stoull(argv[4]);
    if (k > 30 || d == 0 || !(d & 1) || begin < 1 || end < begin) return 2;
    U step = (U(2) << k) * d;
    if (W(step) * end >= (W(1) << 63)) return 2;
    constexpr unsigned limit = 8192, width = 1U << 19;
    std::vector<bool> sieve(limit + 1, true);
    std::vector<std::pair<U, U>> residues;
    for (unsigned p = 2; p <= limit; ++p) {
        if (!sieve[p]) continue;
        if (p <= limit/p)
            for (unsigned j = p*p; j <= limit; j += p) sieve[j] = false;
        if (step % p != 0) residues.emplace_back(p, p - power(step, p-2, p));
    }
    for (U lo = begin; lo <= end; lo += width) {
        U size = std::min<U>(width, end-lo+1);
        std::vector<bool> good(size, true);
        for (auto [p, residue] : residues) {
            for (U j = (residue+p-lo%p)%p; j < size; j += p) {
                if (step*(lo+j)+1 != p) good[j] = false;
            }
        }
        for (U j = 0; j < size; ++j) {
            if (!good[j]) continue;
            U candidate = step*(lo+j)+1;
            if (power(base, (U(1)<<k)*d, candidate) == candidate-1)
                std::cout << k << " " << d << " " << candidate << "\n";
        }
    }
}
