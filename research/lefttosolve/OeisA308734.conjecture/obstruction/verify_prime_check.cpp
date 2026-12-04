// Fixed independent check up to 10^8. Use base-p digits instead of pow modulo p^2.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

using u64 = std::uint64_t;
struct Digits { u64 lo, hi; };

Digits multiply(Digits x, Digits y, u64 p) {
    u64 low_product = x.lo * y.lo;
    return {low_product % p,
            (low_product / p + x.lo * y.hi + x.hi * y.lo) % p};
}

bool exceptional(u64 g, u64 p) {
    Digits acc = {1, 0}, t = {g, 0};
    // As p is odd, z^2 = 1 mod p^2 iff z = +/-1 mod p^2.
    for (u64 e = (p - 1) / 2; e != 0; e /= 2) {
        if (e % 2) acc = multiply(acc, t, p);
        t = multiply(t, t, p);
    }
    return (acc.lo == 1 && acc.hi == 0)
        || (acc.lo == p - 1 && acc.hi == p - 1);
}

int main() {
    constexpr u64 bound = 100000000;
    constexpr u64 block = 1000000;
    std::vector<u64> small;
    for (u64 n = 2; n * n <= bound; ++n) {
        bool prime = true;
        for (u64 d : small) {
            if (d * d > n) break;
            if (n % d == 0) { prime = false; break; }
        }
        if (prime) small.push_back(n);
    }
    u64 count = 0, simultaneous = 0;
    for (u64 l = 0; l <= bound; l += block) {
        u64 len = std::min(block, bound - l + 1);
        std::vector<unsigned char> prime(len, 1);
        for (u64 d : small) {
            u64 start = std::max(d*d, ((l+d-1)/d)*d);
            for (u64 q = start; q < l + len; q += d) prime[q-l] = 0;
        }
        for (u64 i = 3; i < len; i += 4) {
            u64 p = l + i;
            if (p == 3 || !prime[i]) continue;
            ++count;
            bool e3 = exceptional(3, p), e5 = exceptional(5, p);
            if (e3 || e5) std::cout << p << " base3=" << e3 << " base5=" << e5 << "\n";
            if (e3 && e5) ++simultaneous;
        }
    }
    std::cout << "eligible_primes=" << count << " simultaneous=" << simultaneous << "\n";
}
