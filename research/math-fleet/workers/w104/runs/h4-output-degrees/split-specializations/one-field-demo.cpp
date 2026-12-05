#include <algorithm>
#include <cstdint>
#include <iostream>
#include <vector>

// The cycle check proves that the residue class of X enumerates every nonzero
// element, so the supplied binary polynomial is primitive and irreducible.
int main() {
    uint32_t d, m, poly;
    while (std::cin >> d >> m >> poly) {
        const uint32_t q = uint32_t(1) << m, N = q - 1;
        std::vector<uint32_t> group(N), powerD(q), powerPrev(q);
        std::vector<uint8_t> pairs(q);
        uint32_t x = 1;
        for (uint32_t i = 0; i < N; ++i) {
            if (x == 0 || (i && x == 1)) return 1;
            group[i] = x;
            x <<= 1;
            if (x & q) x ^= poly;
        }
        if (x != 1) return 2;
        for (uint32_t i = 0; i < N; ++i) {
            powerD[group[i]] = group[uint64_t(d)*i % N];
            powerPrev[group[i]] = group[uint64_t(d-1)*i % N];
        }
        for (uint32_t a = 0; a < q; a += 2) {
            if (powerPrev[a] == powerPrev[a^1]) continue;
            auto &count = pairs[powerD[a] ^ powerD[a^1]];
            if (count != 255) ++count;
        }
        auto it = std::max_element(pairs.begin(),pairs.end());
        std::cout << d << ' ' << m << ' ' << poly << ' ' << (2 * unsigned(*it))
                  << ' ' << (it-pairs.begin()) << '\n';
    }
}
