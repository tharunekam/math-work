#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using u32 = std::uint32_t;
using u64 = std::uint64_t;
constexpr u32 P = 998244353;

u32 power(u32 a, u32 n) {
    u64 x = a, result = 1;
    while (n != 0) {
        if (n & 1) result = result * x % P;
        x = x * x % P;
        n >>= 1;
    }
    return static_cast<u32>(result);
}

void transform(std::vector<u32>& a, bool inverse) {
    const int n = static_cast<int>(a.size());
    for (int i = 1, j = 0; i < n; ++i) {
        int bit = n >> 1;
        while (j & bit) { j ^= bit; bit >>= 1; }
        j ^= bit;
        if (i < j) std::swap(a[i], a[j]);
    }
    for (int len = 2; len <= n; len *= 2) {
        u32 root = power(3, (P - 1) / len);
        if (inverse) root = power(root, P - 2);
        for (int i = 0; i < n; i += len) {
            u64 w = 1;
            for (int j = 0; j < len / 2; ++j) {
                const u32 x = a[i + j];
                const u32 y = w * a[i + j + len / 2] % P;
                const u32 plus = x + y;
                a[i + j] = plus >= P ? plus - P : plus;
                a[i + j + len / 2] = x >= y ? x - y : x + P - y;
                w = w * root % P;
            }
        }
    }
    if (inverse) {
        const u32 scale = power(n, P - 2);
        for (u32& x : a) x = static_cast<u64>(x) * scale % P;
    }
}

void solve(u32 p, unsigned T) {
    if (p < 3 || p > (1u << 22) || !T) throw std::runtime_error("invalid input");
    const u32 d = T / std::gcd(T, 6u);
    int n = 1;
    while (n < 2 * static_cast<int>(p) - 1) n *= 2;
    if ((P - 1) % n) throw std::runtime_error("NTT length");
    std::array<std::vector<u32>, 4> tables;
    for (auto& v : tables) v.resize(n);
    auto& a0 = tables[0]; auto& a1 = tables[1];
    auto& b0 = tables[2]; auto& b1 = tables[3];
    u32 a = 0, b = 1;
    for (u32 i = 0; i < 6*d; ++i) {
        const u32 square = static_cast<u64>(a) * a % p;
        if (i % 3) { ++a1[a]; ++b1[square]; }
        else { ++a0[a]; ++b0[square]; }
        const u32 next = (a + b) % p;
        a = b; b = next;
    }
    if (a != 0 || b != 1) throw std::runtime_error("Fibonacci pair period");
    const u64 cap = static_cast<u64>(6*d) * std::max(
        *std::max_element(a0.begin(), a0.begin()+p),
        *std::max_element(a1.begin(), a1.begin()+p));
    if (cap >= P) throw std::runtime_error("exact count may wrap");
    for (auto& v : tables) transform(v, false);
    for (int i = 0; i < n; ++i) {
        const u32 even = (static_cast<u64>(a0[i]) * b1[i]
                        + static_cast<u64>(a1[i]) * b0[i]) % P;
        const u32 odd = static_cast<u64>(a1[i]) * b1[i] % P;
        a0[i] = even; a1[i] = odd;
    }
    transform(a0, true); transform(a1, true);
    std::array<u64,2> maxima{}, sums{};
    for (int parity = 0; parity < 2; ++parity) {
        const auto& result = tables[parity];
        for (u32 r = 0; r < p; ++r) {
            const u64 value = result[r] + (r + p < static_cast<u32>(n) ? result[r+p] : 0);
            if (value > cap) throw std::runtime_error("convolution mismatch");
            maxima[parity] = std::max(maxima[parity], value);
            sums[parity] += value;
        }
        if (sums[parity] != 16ull*d*d) throw std::runtime_error("lost a legal pair");
    }
    std::cout << p << " " << T << " " << d << " " << maxima[0] << " " << maxima[1] << "\n";
}

int main() {
    for (u32 divisor = 2; static_cast<u64>(divisor) * divisor <= P; ++divisor)
        if (P % divisor == 0) throw std::runtime_error("composite transform modulus");
    if (power(3, P - 1) != 1 || power(3, (P - 1) / 2) == 1
        || power(3, (P - 1) / 7) == 1 || power(3, (P - 1) / 17) == 1)
        throw std::runtime_error("invalid primitive root");
    u32 p, T;
    while (std::cin >> p >> T) solve(p,T);
}
