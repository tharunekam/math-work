// Check all proper subsets of an abstract cyclic coloring of K18.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

int main() {
    constexpr int n = 18;
    constexpr unsigned full = (1u << n) - 1;
    for (int low = 1; low <= 9; ++low) {
        for (int high = low + 1; high <= 9; ++high) {
            if ((high - low) % 2 == 0) continue;
            std::array<std::array<unsigned, n>, n> colors{};
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < n; ++j) {
                    if (i == j) continue;
                    int step = std::min((i - j + n) % n, (j - i + n) % n);
                    colors[i][j] = 1u << (step == high ? low : step);
                }
            }
            int max_apices = 0;
            for (int i = 0; i < n; ++i) {
                for (int j = 0; j < i; ++j) {
                    int count = 0;
                    for (int k = 0; k < n; ++k)
                        if (k != i && k != j && colors[k][i] == colors[k][j]) ++count;
                    max_apices = std::max(count, max_apices);
                }
            }
            std::vector<unsigned> palettes(full + 1);
            unsigned failures = 0;
            for (unsigned set = 1; set <= full; ++set) {
                unsigned prev = set & (set - 1);
                int first = std::countr_zero(set);
                unsigned palette = palettes[prev];
                for (unsigned x = prev; x; x &= x - 1)
                    palette |= colors[first][std::countr_zero(x)];
                palettes[set] = palette;
                if (set != full && std::popcount(palette) < std::popcount(set) / 2)
                    ++failures;
            }
            std::cout << low << ' ' << high << ' ' << std::popcount(palettes[full])
                      << ' ' << max_apices << ' ' << failures << '\n';
        }
    }
}
