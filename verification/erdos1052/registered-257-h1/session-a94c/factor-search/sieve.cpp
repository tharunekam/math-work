#include <algorithm>
#include <array>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>

using U64 = std::uint64_t;
using U128 = __uint128_t;

static U64 number(const char* text) {
    U64 result;
    const char* end = text + std::strlen(text);
    auto parsed = std::from_chars(text, end, result);
    if (parsed.ec != std::errc{} || parsed.ptr != end) std::exit(2);
    return result;
}

struct Progression { unsigned prime, residue; };

int main(int argc, char** argv) {
    if (argc != 4) {
        std::fprintf(stderr, "usage: sieve LEVEL FIRST_K LAST_K\n");
        return 2;
    }
    const U64 level = number(argv[1]), first = number(argv[2]), last = number(argv[3]);
    if (level < 2 || level > 32 || first < 1 || first > last) return 2;
    const U64 stride = U64{1} << level;
    if (last > (UINT64_MAX - 1) / stride) return 2;
    constexpr unsigned bound = 65535;
    constexpr U64 block = U64{1} << 20;
    std::array<bool, bound + 1> composite{};
    std::vector<Progression> sieves;
    for (unsigned p = 3; p <= bound; p += 2) {
        if (composite[p]) continue;
        for (U64 m = U64{p} * p; m <= bound; m += 2*p) composite[m] = true;
        unsigned inverse = 1;
        for (unsigned j = 0; j < level; ++j) {
            if (inverse % 2) inverse += p;
            inverse /= 2;
        }
        sieves.push_back({p, p - inverse});
    }
    // For prime q = 1 + k*2^level dividing 257^(2^(level-1))+1,
    // Euler's criterion and reciprocity give (q/257) = (-1)^k.
    std::array<bool, 257> square{};
    for (int j = 1; j < 257; ++j) square[j*j % 257] = true;
    std::array<unsigned char, 514> admissible{};
    for (unsigned k = 0; k < admissible.size(); ++k) {
        const unsigned r = static_cast<unsigned>((1 + k*stride) % 257);
        admissible[k] = r && square[r] == (k % 2 == 0);
    }
    std::vector<unsigned char> live(block);
    U64 last_report = first, tested = 0, hits = 0;
    for (U64 lo = first; lo <= last; lo += block) {
        const U64 count = std::min(block,last - lo + 1);
        for (U64 i = 0, residue = lo % 514; i < count; ++i) {
            live[i] = admissible[residue];
            if (++residue == 514) residue = 0;
        }
        for (auto [p, residue] : sieves) {
            U64 i = (residue + p - lo%p) % p;
            // A sieve prime may itself equal q in the low-level controls.
            if (i < count && 1 + (lo+i)*stride == p) i += p;
            for (; i < count; i += p) live[i] = 0;
        }
        for (U64 i = 0; i < count; ++i) {
            if (!live[i]) continue;
            const U64 k = lo+i, q = 1 + k*stride;
            U64 x = 257 % q;
            for (unsigned j = 1; j < level; ++j) x = static_cast<U64>(U128{x} * x % q);
            ++tested;
            if (x == q-1) {
                // A residue hit is exact. Independently determine its primality.
                std::printf("HIT %llu %llu\n",(unsigned long long)k,(unsigned long long)q);
                std::fflush(stdout);
                ++hits;
            }
        }
        U64 hi = lo+count-1;
        if (hi-last_report+1 >= 32*block || hi == last) {
            std::printf("RANGE %llu %llu TESTED %llu HITS %llu\n",
                (unsigned long long)last_report,(unsigned long long)hi,
                (unsigned long long)tested,(unsigned long long)hits);
            std::fflush(stdout);
            last_report = hi+1; tested = 0; hits = 0;
        }
    }
}
