#include <algorithm>
#include <array>
#include <cstdlib>
#include <iostream>
#include <vector>
int main() {
    constexpr int width = 8, modulus = 390625, lifts = 256;
    std::array<std::array<int, 10000>, 10> edges {};
    for (int d = 0; d < 10; ++d) {
        for (int x = 0; x < 10000; ++x) {
            const int units = x % 10, tens = (x / 10) % 10;
            const int hundreds = (x / 100) % 10, thousands = x / 1000;
            edges[d][x] = std::abs(d - units) + 10 * std::abs(units - tens)
                + 100 * std::abs(tens - hundreds) + 1000 * std::abs(hundreds - thousands);
        }
    }
    std::vector<int> counts(modulus);
    std::array<int, lifts> touched {};
    for (int d = 0; d < 5; ++d) {
        int best = 0, best_a = 0, best_b = 0;
        for (int a = 0; a < modulus; ++a) {
            for (int j = 0, x = a; j < lifts; ++j, x += modulus) {
                const int low = x % 10000, high = x / 10000;
                const int b = (edges[d][low] + 10000 * edges[low/1000][high]) % modulus;
                touched[j] = b;
                if (++counts[b] > best) {
                    best = counts[b]; best_a = a; best_b = b;
                }
            }
            for (int b : touched) counts[b] = 0;
        }
        std::cout << width << ',' << d << ',' << best << ',' << best_a << ',' << best_b << std::endl;
    }
}
