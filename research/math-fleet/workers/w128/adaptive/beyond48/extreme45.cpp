// Enumerate all 24-point four-progression-free subsets of the 45-position interval.
// Paths process available positions in increasing order. A chosen point c forbids
// c+d whenever c-2d and c-d have both been chosen already.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>

using Mask = std::uint64_t;
constexpr int width = 45, target = 24;
constexpr Mask universe = (Mask{1} << width) - 1;
struct Pair { Mask prior, next; };
std::array<std::array<Pair, 16>, width> pairs{};
std::array<int, width> sizes{};
std::uint64_t nodes = 0, count = 0;
std::ofstream output;

void visit(Mask chosen, Mask available, int needed) {
    ++nodes;
    if (needed == 0) { output << chosen << '\n'; ++count; return; }
    while (std::popcount(available) >= needed) {
        const int i = std::countr_zero(available);
        const Mask bit = Mask{1} << i;
        available ^= bit;
        Mask child = available;
        for (int j=0; j<sizes[i]; ++j) {
            const auto &pair = pairs[i][j];
            if ((chosen & pair.prior) == pair.prior) child &= ~pair.next;
        }
        visit(chosen | bit, child, needed - 1);
    }
}
int main(int argc, char **argv) {
    if (argc != 2) return 2;
    output.open(argv[1]); if (!output) return 2;
    for (int i=0; i<width; ++i)
        for (int d=1; 2*d<=i && i+d<width; ++d)
            pairs[i][sizes[i]++] = {(Mask{1} << (i-2*d)) | (Mask{1} << (i-d)), Mask{1} << (i+d)};
    visit(0, universe, target);
    std::cout << "{\"width\":45,\"size\":24,\"patterns\":" << count << ",\"nodes\":" << nodes << "}\n";
}
