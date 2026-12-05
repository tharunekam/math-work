// Reference for the eight 76-row fixtures. Exhaust all sets of up to four
// additional bit flips, with at most three additions; accumulate ordered
// representation counts directly as intersections of a set and its reflection.
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

constexpr int H = 76, first = 64;
using Mask = unsigned __int128;
std::array<int, H + 1> low{}, high{};
Mask donor;
std::vector<int> unfixed;
std::uint64_t tested = 0, feasible = 0, needs_h = 0, extra_removal = 0, full_radius = 0;

int count(Mask value) {
    return std::popcount(static_cast<std::uint64_t>(value))
         + std::popcount(static_cast<std::uint64_t>(value >> 64));
}

void examine(Mask set, Mask reflection, int edits, int insertions) {
    ++tested;
    for (int n = first; n < H; ++n) {
        int r = count(set & (reflection >> (H - n)));
        if (r < low[n] || r > high[n]) return;
    }
    int r = count(set & reflection);
    if (r > high[H]) return;
    if (r < low[H]) {
        if (!(set & 1) || r + 2 < low[H] || r + 2 > high[H]) return;
        ++needs_h;
    }
    ++feasible;
    extra_removal += edits > insertions;
    full_radius += edits == 4;
}

void enumerate(int start, int edits, int insertions, Mask set, Mask reflection) {
    examine(set, reflection, edits, insertions);
    if (edits == 4) return;
    for (int i = start; i < static_cast<int>(unfixed.size()); ++i) {
        int x = unfixed[i];
        Mask bit = Mask{1} << x;
        int added = insertions + ((donor & bit) == 0);
        if (added <= 3)
            enumerate(i + 1, edits + 1, added, set ^ bit, reflection ^ (Mask{1} << (H - x)));
    }
}

int main() {
    int h, size;
    if (!(std::cin >> h >> size) || h != H) return 2;
    Mask reflected = 0;
    for (int j = 0; j < size; ++j) {
        int x;
        if (!(std::cin >> x) || x < 0 || x >= H || (donor & (Mask{1} << x))) return 2;
        donor |= Mask{1} << x;
        reflected |= Mask{1} << (H - x);
    }
    for (int n = first; n <= H; ++n)
        if (!(std::cin >> low[n] >> high[n])) return 2;
    std::vector<int> pairs;
    for (int x = 1; 2 * x < H; ++x)
        if ((donor & (Mask{1} << x)) && (donor & (Mask{1} << (H - x)))) pairs.push_back(x);
    if (pairs.size() != 4 || (donor & (Mask{1} << (H / 2)))) return 2;
    for (int signs = 0; signs < 16; ++signs) {
        Mask removed = 0, removed_reflected = 0;
        for (int j = 0; j < 4; ++j) {
            int x = signs & (1 << j) ? H - pairs[j] : pairs[j];
            removed |= Mask{1} << x;
            removed_reflected |= Mask{1} << (H - x);
        }
        unfixed.clear();
        for (int x = 0; x < H; ++x)
            if (!(removed & (Mask{1} << x))) unfixed.push_back(x);
        enumerate(0, 0, 0, donor ^ removed, reflected ^ removed_reflected);
    }
    std::cout << tested << ' ' << feasible << ' ' << needs_h << ' ' << extra_removal << ' ' << full_radius << '\n';
}
