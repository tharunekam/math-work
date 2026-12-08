// Enumerate all odd inert primes.  p^2 fits uint64_t on the stated domain.
#include <charconv>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <limits>
#include <string_view>
#include <vector>

using u64 = std::uint64_t;
using wide = __uint128_t;

u64 powmod(u64 x, u64 k, u64 m) {
    u64 y = 1;
    while (k) {
        if (k & 1) y = static_cast<u64>(wide(y) * x % m);
        x = static_cast<u64>(wide(x) * x % m);
        k >>= 1;
    }
    return y;
}

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    std::string_view arg(argv[1]);
    u64 bound;
    auto [end, error] = std::from_chars(arg.data(), arg.data()+arg.size(), bound);
    if (error != std::errc{} || end != arg.data()+arg.size() || bound < 3 ||
        bound > std::numeric_limits<std::uint32_t>::max()) return 2;
    auto start = std::chrono::steady_clock::now();
    std::vector<bool> composite(bound/2+1, false);
    for (u64 i = 3; i <= bound/i; i += 2) {
        if (!composite[i/2])
            for (u64 j = i*i; j <= bound; j += 2*i) composite[j/2] = true;
    }
    u64 inert = 0, common = 0;
    for (u64 p = 3; p <= bound; p += 4) {
        if (composite[p/2]) continue;
        ++inert;
        if (p == 3) {
            if (powmod(25, 2, 9) == 1) return 3;
            continue;
        }
        if (powmod(9, p-1, p*p) == 1) {
            u64 residue = powmod(25, p-1, p*p);
            if (residue == 1) ++common;
            std::cout << "exception_for_9 " << p << " quotient_25 " << (residue-1)/p << '\n';
        }
    }
    std::cout << "bound " << bound << " inert_primes " << inert << " common_exceptions " << common << '\n';
    std::cout << "wall_seconds " << std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count() << '\n';
    return common == 0 ? 0 : 1;
}
