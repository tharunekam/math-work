#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Integer = std::uint64_t;

Integer permanent(const std::vector<unsigned>& bands) {
    const unsigned n = bands.size();
    std::vector<Integer> partial(1u << n, 0);
    partial[0] = 1;
    for (unsigned mask = 1; mask < partial.size(); ++mask) {
        const unsigned row = __builtin_popcount(mask) - 1;
        for (unsigned remaining = mask; remaining; remaining &= remaining - 1) {
            const unsigned column = __builtin_ctz(remaining);
            const unsigned distance = row > column ? row - column : column - row;
            partial[mask] += bands[distance] * partial[mask ^ (1u << column)];
        }
    }
    return partial.back();
}

std::size_t rank(const std::vector<unsigned>& bands) {
    std::size_t result = 0;
    for (std::size_t i = 1; i < bands.size(); ++i) {
        unsigned smaller = 0;
        for (std::size_t j = i + 1; j < bands.size(); ++j) {
            smaller += bands[j] < bands[i];
        }
        result = result * (bands.size() - i) + smaller;
    }
    return result;
}

void print_bands(const std::vector<unsigned>& bands) {
    for (unsigned i = 1; i < bands.size(); ++i) {
        if (i > 1) std::cout << ',';
        std::cout << bands[i];
    }
}

int main(int argc, char** argv) {
    const unsigned maximum = argc > 1 ? std::stoul(argv[1]) : 10;
    if (maximum > 11 || maximum < 3) throw std::runtime_error("supported orders are 3 through 11");
    for (unsigned n = 3; n <= maximum; ++n) {
        std::vector<unsigned> bands(n);
        std::iota(bands.begin(), bands.end(), 0);
        std::vector<Integer> values;
        do {
            if (rank(bands) != values.size()) throw std::runtime_error("permutation rank mismatch");
            values.push_back(permanent(bands));
        } while (std::next_permutation(bands.begin() + 1, bands.end()));
        std::uint64_t edges = 0;
        std::uint64_t equalities = 0;
        do {
            const auto before = values[rank(bands)];
            for (unsigned d = 1; d + 1 < n; ++d) {
                if (bands[d] <= bands[d + 1]) continue;
                std::swap(bands[d], bands[d + 1]);
                const auto after = values[rank(bands)];
                ++edges;
                equalities += after == before;
                if (after > before) {
                    std::swap(bands[d], bands[d + 1]);
                    std::cout << "{\"n\":" << n << ",\"first_band\":" << d
                              << ",\"permutation\":[";
                    print_bands(bands);
                    std::cout << "],\"before\":\"" << before << "\",\"after\":\""
                              << after << "\",\"nonincreasing\":false}" << std::endl;
                    return 0;
                }
                std::swap(bands[d], bands[d + 1]);
            }
        } while (std::next_permutation(bands.begin() + 1, bands.end()));
        std::cout << "{\"n\":" << n << ",\"permutations\":" << values.size()
                  << ",\"adjacent_inversion_edges\":" << edges
                  << ",\"equalities\":" << equalities
                  << ",\"nonincreasing\":true}" << std::endl;
    }
}
