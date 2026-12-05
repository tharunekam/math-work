// Minimum missed cells for the anchored moduli 3^e*q, e = 1,2,3.
// Compile with: c++ -O2 -std=c++17 layered_star.cc -o layered_star
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

constexpr std::array<int, 7> digit_count{4, 6, 10, 12, 16, 18, 22};
constexpr unsigned count = 1U << digit_count.size();
constexpr unsigned full = count - 1;
using Cells = std::uint32_t;
constexpr Cells infinity = std::numeric_limits<Cells>::max();

int main() {
    // A, B, C specify which q's prefixes of lengths one, two, three go left.
    // The flattened arrays use B as the major axis and C as the minor axis.
    std::vector<Cells> half(count * count * count);
    std::vector<Cells> leaf(count * count), quarter(count * count);
    for (unsigned a = 0; a < count; ++a) {
        for (unsigned b = 0; b < count; ++b) {
            for (unsigned x = 0; x < count; ++x) {
                Cells cells = 1;
                for (unsigned i = 0; i < digit_count.size(); ++i) {
                    const int matches = ((a >> i) & 1) + ((b >> i) & 1) + ((x >> i) & 1);
                    cells *= digit_count[i] - matches;
                }
                leaf[b * count + x] = cells;
            }
            for (unsigned c = 0; c < count; ++c) {
                Cells best = infinity;
                for (unsigned x = c;; x = (x - 1) & c) {
                    best = std::min(best, leaf[b * count + x] + leaf[b * count + (c ^ x)]);
                    if (x == 0) break;
                }
                quarter[b * count + c] = best;
            }
        }
        for (unsigned b = 0; b < count; ++b) {
            for (unsigned c = 0; c < count; ++c) {
                Cells best = infinity;
                for (unsigned x = b;; x = (x - 1) & b) {
                    for (unsigned y = c;; y = (y - 1) & c) {
                        const Cells cells = quarter[x * count + y]
                                          + quarter[(b ^ x) * count + (c ^ y)];
                        best = std::min(best, cells);
                        if (y == 0) break;
                    }
                    if (x == 0) break;
                }
                half[(a * count + b) * count + c] = best;
            }
        }
    }
    Cells minimum = infinity;
    for (unsigned a = 0; a < count; ++a)
        for (unsigned b = 0; b < count; ++b)
            for (unsigned c = 0; c < count; ++c) {
                const auto index = (a * count + b) * count + c;
                const auto opposite = ((full ^ a) * count + (full ^ b)) * count + (full ^ c);
                minimum = std::min(minimum, half[index] + half[opposite]);
            }
    std::cout << minimum << '\n';
}

