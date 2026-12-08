// Find possible prime divisors of 53^(d*2^18)+1 for d=1 and d=3.
// Every such odd prime is 1 modulo 2^19. Sieving only known divisors
// preserves all prime candidates. A printed congruence still needs a prime certificate.
#include <algorithm>
#include <charconv>
#include <cstdint>
#include <iostream>
#include <string_view>
#include <vector>

using Word = std::uint64_t;
using Wide = __uint128_t;
constexpr Word stride = Word{1} << 19;
constexpr Word blockSize = Word{1} << 19;
constexpr unsigned sieveLimit = 65535;

Word multiplyMod(Word a, Word b, Word modulus) {
    return static_cast<Word>(static_cast<Wide>(a) * b % modulus);
}

Word powerMod(Word base, Word exponent, Word modulus) {
    Word value = 1;
    while (exponent > 0) {
        if (exponent % 2 == 1) value = multiplyMod(value, base, modulus);
        base = multiplyMod(base, base, modulus);
        exponent /= 2;
    }
    return value;
}

struct SieveClass {
    unsigned prime;
    unsigned residue;
};

std::vector<SieveClass> sieveClasses() {
    std::vector<bool> composite(sieveLimit + 1);
    std::vector<SieveClass> classes;
    for (unsigned p = 3; p <= sieveLimit; p += 2) {
        if (composite[p]) continue;
        for (Word v = Word{p} * p; v <= sieveLimit; v += 2 * p) composite[v] = true;
        // j = -stride^(-1) modulo p gives stride*j+1 = 0 modulo p.
        auto residue = static_cast<unsigned>(p - powerMod(stride % p, p - 2, p));
        classes.push_back({p, residue});
    }
    return classes;
}

bool readIndex(std::string_view s, Word &n) {
    auto [ptr, ec] = std::from_chars(s.begin(), s.end(), n);
    return ec == std::errc{} && ptr == s.end() && n >= 1 && n <= (UINT64_MAX - 1) / stride;
}

int main(int argc, char **argv) {
    Word first, last;
    if (argc != 3 || !readIndex(argv[1], first) || !readIndex(argv[2], last) || first > last) {
        std::cerr << "usage: scan FIRST_J LAST_J (positive inclusive indices)\n";
        return 2;
    }
    auto classes = sieveClasses();
    Word tested = 0, hits = 0;
    std::vector<unsigned char> struck(blockSize);
    for (Word low = first; low <= last; low += blockSize) {
        auto size = std::min(blockSize, last - low + 1);
        std::fill_n(struck.begin(), size, 0);
        for (auto [p, residue] : classes) {
            for (Word pos = (residue + p - low % p) % p; pos < size; pos += p) {
                struck[pos] = 1;
            }
        }
        for (Word offset = 0; offset < size; ++offset) {
            if (struck[offset]) continue;
            Word j = low + offset, q = stride * j + 1;
            Word x = 53;
            for (int i = 0; i < 18; ++i) x = multiplyMod(x, x, q);
            ++tested;
            bool pure = x == q - 1;
            // For a prime of exact order 3*2^19, j is divisible by 3.
            bool triple = !pure && j % 3 == 0 && multiplyMod(multiplyMod(x, x, q), x, q) == q - 1;
            if (pure || triple) {
                std::cout << "candidate j=" << j << " q=" << q << " d=" << (pure ? 1 : 3) << std::endl;
                ++hits;
            }
        }
    }
    std::cout << "first_j=" << first << " last_j=" << last
              << " tested_after_sieve=" << tested << " candidate_hits=" << hits << '\n';
}
