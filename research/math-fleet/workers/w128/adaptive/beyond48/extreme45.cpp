// Enumerate all 24-point four-progression-free subsets of the 45-position interval.
// Paths process available positions in increasing order. A chosen point c forbids
// c+d whenever c-2d and c-d have both been chosen already.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <cstdlib>
#include <iostream>
#include <queue>
#include <utility>

using Mask = std::uint64_t;
constexpr int width = 45;
constexpr Mask universe = (Mask{1} << width) - 1;
struct Pair { Mask prior, next; };
std::array<std::array<Pair, 16>, width> pairs{};
std::array<int, width> sizes{};
std::uint64_t nodes = 0, count = 0;
std::ofstream output;
std::size_t sampleLimit = 0;
std::priority_queue<std::pair<Mask,Mask>> sample;
Mask hashMask(Mask m) {
    m += 0x9e3779b97f4a7c15ULL;
    m = (m ^ (m >> 30)) * 0xbf58476d1ce4e5b9ULL;
    m = (m ^ (m >> 27)) * 0x94d049bb133111ebULL;
    return m ^ (m >> 31);
}
void record(Mask mask) {
    ++count;
    if (!sampleLimit) { output << mask << '\n'; return; }
    const auto item = std::pair{hashMask(mask), mask};
    if (sample.size() < sampleLimit) sample.push(item);
    else if (item < sample.top()) { sample.pop(); sample.push(item); }
}

void visit(Mask chosen, Mask available, int needed) {
    ++nodes;
    if (needed == 0) { record(chosen); return; }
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
    if (argc < 2 || argc > 4) return 2;
    const int target = argc >= 3 ? std::atoi(argv[2]) : 24;
    if (target < 1 || target > width) return 2;
    if (argc == 4) sampleLimit = std::strtoull(argv[3], nullptr, 10);
    output.open(argv[1]); if (!output) return 2;
    for (int i=0; i<width; ++i)
        for (int d=1; 2*d<=i && i+d<width; ++d)
            pairs[i][sizes[i]++] = {(Mask{1} << (i-2*d)) | (Mask{1} << (i-d)), Mask{1} << (i+d)};
    visit(0, universe, target);
    while (!sample.empty()) { output << sample.top().second << '\n'; sample.pop(); }
    std::cout << "{\"width\":45,\"size\":" << target << ",\"patterns\":" << count << ",\"nodes\":" << nodes << "}\n";
}
