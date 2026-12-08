#include <cmath>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>

using U = unsigned __int128;
using U64 = std::uint64_t;

struct Factor {
    U divisor, complement;
};

U read_natural() {
    std::string digits;
    std::cin >> digits;
    U value = 0;
    for (char c : digits) value = 10 * value + (c - '0');
    return value;
}

std::vector<Factor> read_factors() {
    U difference = read_natural();
    unsigned count;
    std::cin >> count;
    std::vector<Factor> result;
    for (unsigned i = 0; i < count; ++i) {
        U divisor = read_natural();
        result.push_back({divisor, difference / divisor});
    }
    return result;
}

U64 square_root(U value) {
    U64 root = static_cast<U64>(std::sqrt(static_cast<long double>(value)));
    while (U(root) * root > value) --root;
    while (U(root + 1) * (root + 1) <= value) ++root;
    return root;
}

void inspect_ratio(U numerator, U denominator, unsigned factor_index) {
    if (denominator == 0 || numerator < denominator || numerator % denominator != 0) return;
    U ratio = numerator / denominator;
    // Every integer square has its mod-16 residue in this set.
    const unsigned mask = (1u << 0) | (1u << 1) | (1u << 4) | (1u << 9);
    if ((mask & (1u << (ratio % 16))) == 0) return;
    U64 root = square_root(ratio);
    if (U(root) * root == ratio) std::cout << factor_index << ' ' << root << '\n';
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    unsigned tasks;
    if (!(std::cin >> tasks)) return 1;
    for (unsigned t = 0; t < tasks; ++t) {
        auto first = read_factors();
        auto second = read_factors();
        std::cout << "task " << t << '\n';
        for (unsigned i = 0; i < first.size(); ++i) {
            auto [e, a] = first[i];
            for (auto [f, b] : second) {
                // Equal signed differences, giving Q²=(e-f)/(a-b).
                if (e > f && a > b) inspect_ratio(e - f, a - b, i);
                if (e < f && a < b) inspect_ratio(f - e, b - a, i);
                // Opposite signed differences, giving Q²=(e+f)/(a+b).
                inspect_ratio(e + f, a + b, i);
            }
        }
    }
    return std::cin.bad() || !std::cout ? 1 : 0;
}
