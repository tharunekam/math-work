// Exhaustively optimize the right half for each supplied clean 23-point left mask.
// Each 4-AP projects to a forbidden subset on the right when its left sites are present.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>

using Word = std::uint64_t;
constexpr Word full = (Word{1} << 45) - 1;
constexpr int block = 15;
constexpr Word block_mask = (Word{1} << block) - 1;

struct Progression { Word left, right; };
struct Exclusion { Word prior, last; };
using Bounds = std::array<int, 1 << block>;

Bounds short_bounds() {
    // Exact largest progression-free subset of every available subset in a 15-site block.
    Bounds bounds{};
    std::vector<Word> progressions;
    for (int d = 1; d*3 < block; ++d) {
        for (int a = 0; a+3*d < block; ++a) {
            Word ap = 0;
            for (int k = 0; k < 4; ++k) ap |= Word{1} << (a+k*d);
            progressions.push_back(ap);
        }
    }
    for (Word w = 1; w <= block_mask; ++w) {
        auto found = std::find_if(progressions.begin(), progressions.end(),
                                  [w](Word ap) { return (w & ap) == ap; });
        if (found == progressions.end()) {
            bounds[w] = std::popcount(w);
        } else {
            for (Word sites = *found; sites; sites &= sites-1) {
                Word bit = sites & -sites;
                bounds[w] = std::max(bounds[w], bounds[w ^ bit]);
            }
        }
    }
    return bounds;
}

struct Search {
    const Bounds &bounds;
    std::array<std::vector<Exclusion>, 45> exclusions{};
    Word initial = full;
    Word best_word = 0;
    int best = 0;
    std::uint64_t calls = 0;

    void forbid(Word subset) {
        if (!subset) std::abort();
        const int last = std::bit_width(subset)-1;
        Word prior = subset ^ (Word{1} << last);
        if (!prior) {
            initial &= ~(Word{1} << last);
            return;
        }
        int next = std::bit_width(prior)-1;
        exclusions[next].push_back({prior ^ (Word{1} << next), Word{1} << last});
    }

    int bound(Word available) const {
        return bounds[available & block_mask] + bounds[(available >> block) & block_mask]
               + bounds[available >> (2*block)];
    }

    void visit(Word available, Word chosen, int size) {
        ++calls;
        if (size > best) { best = size; best_word = chosen; }
        while (size + bound(available) > best) {
            Word next = available & -available;
            available ^= next;
            Word tail = available;
            int j = std::countr_zero(next);
            for (const auto &ex : exclusions[j]) {
                if ((chosen & ex.prior) == ex.prior) tail &= ~ex.last;
            }
            visit(tail, chosen | next, size+1);
        }
    }
};

int main() {
    auto bounds = short_bounds();
    std::vector<Progression> progressions;
    for (int d = 1; d*3 < 90; ++d) {
        for (int a = 0; a+3*d < 90; ++a) {
            Progression ap{};
            for (int k = 0; k < 4; ++k) {
                int i = a+k*d;
                if (i < 45) ap.left |= Word{1} << i;
                else ap.right |= Word{1} << (i-45);
            }
            progressions.push_back(ap);
        }
    }
    Word fixed;
    while (std::cin >> fixed) {
        if (fixed > full || std::popcount(fixed) != 23) return 2;
        Search state{bounds};
        for (const auto &ap : progressions) {
            if ((fixed & ap.left) == ap.left) state.forbid(ap.right);
        }
        state.visit(state.initial, 0, 0);
        if (std::popcount(state.best_word) != state.best) return 3;
        for (const auto &ap : progressions) {
            if ((fixed & ap.left) == ap.left && (state.best_word & ap.right) == ap.right) return 4;
        }
        std::cout << fixed << '\t' << state.best << '\t' << state.best_word << '\t'
                  << state.calls << '\n';
    }
}
