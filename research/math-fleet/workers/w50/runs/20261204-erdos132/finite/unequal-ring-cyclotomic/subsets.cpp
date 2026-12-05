#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

// Walk the subsets in Gray-code order. A single changed vertex updates precisely
// the edges joining it to the other vertices of the current subset.
int main() {
    unsigned sites, partitions;
    if (!(std::cin >> sites >> partitions) || sites < 8 || sites > 23 || !partitions)
        return 1;
    std::vector<std::uint64_t> checks(sites + 1), hits(sites + 1);
    const unsigned edges = sites * (sites - 1) / 2;
    std::vector<unsigned> minimum(sites + 1, edges + 1);
    for (unsigned p = 0; p < partitions; ++p) {
        std::vector<std::vector<unsigned>> colour(sites, std::vector<unsigned>(sites));
        unsigned colours = 0;
        for (unsigned i = 0; i < sites; ++i) {
            for (unsigned j = i + 1; j < sites; ++j) {
                unsigned label;
                if (!(std::cin >> label) || !label || label > edges) return 2;
                colour[i][j] = colour[j][i] = label;
                colours = std::max(colours, label);
            }
        }
        std::vector<unsigned> count(colours + 1);
        std::vector<int> frequency(edges + 1);
        frequency[0] = colours;
        unsigned mask = 0;
        for (unsigned step = 1; step < (1u << sites); ++step) {
            const unsigned v = std::countr_zero(step), bit = 1u << v;
            const bool add = !(mask & bit);
            for (unsigned other = mask & ~bit; other; other &= other - 1) {
                unsigned& same = count[colour[v][std::countr_zero(other)]];
                --frequency[same];
                if (add) ++same;
                else if (same) --same;
                else return 3;
                ++frequency[same];
            }
            mask ^= bit;
            const unsigned n = std::popcount(mask);
            if (n < 8) continue;
            unsigned rare = 0;
            for (unsigned j = 1; j <= n; ++j) rare += frequency[j];
            minimum[n] = std::min(minimum[n], rare);
            ++checks[n];
            if (rare <= 1) {
                ++hits[n];
                std::cerr << "candidate " << p << ' ' << mask << '\n';
            }
        }
    }
    std::string surplus;
    if (std::cin >> surplus) return 4;
    for (unsigned n = 8; n <= sites; ++n)
        std::cout << n << ' ' << checks[n] << ' ' << hits[n] << ' ' << minimum[n] << '\n';
}
