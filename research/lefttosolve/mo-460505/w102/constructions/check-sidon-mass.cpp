// Independently count labelled dependence spaces, by enumerating unique RREF bases in F3^8.
// The ninth coordinate is always minus the sum of the first eight.
#include <array>
#include <iostream>
#include <vector>

struct Word {
    unsigned pos = 0, neg = 0;
    int weight() const { return __builtin_popcount(pos | neg); }
};
Word neg(Word a) { return {a.neg, a.pos}; }
Word add(Word a, Word b) {
    const unsigned za = ~(a.pos | a.neg), zb = ~(b.pos | b.neg);
    return {(a.pos & zb) | (b.pos & za) | (a.neg & b.neg),
            (a.neg & zb) | (b.neg & za) | (a.pos & b.pos)};
}
std::vector<Word> rows(int pivot, const std::vector<int>& pivots) {
    std::vector<Word> words{{1u << pivot, 0}};
    for (int j = pivot + 1; j < 8; ++j) {
        bool free = true;
        for (int p : pivots) if (p == j) free = false;
        if (!free) continue;
        auto n = words.size();
        for (size_t i = 0; i < n; ++i) {
            Word a = words[i], b = a;
            a.pos |= 1u << j; b.neg |= 1u << j;
            words.push_back(a); words.push_back(b);
        }
    }
    std::vector<Word> good;
    for (Word a : words) {
        int sum = (__builtin_popcount(a.pos) + 2 * __builtin_popcount(a.neg)) % 3;
        if (sum == 1) a.neg |= 1u << 8;
        if (sum == 2) a.pos |= 1u << 8;
        if (a.weight() >= 5) good.push_back(a);
    }
    return good;
}
int main() {
    for (int k : {2, 3}) {
        std::array<long long, 14> counts{};
        for (int mask = 0; mask < 256; ++mask) {
            if (__builtin_popcount(mask) != k) continue;
            std::vector<int> pivots;
            for (int p = 0; p < 8; ++p) if (mask & (1 << p)) pivots.push_back(p);
            auto first = rows(pivots[0], pivots), second = rows(pivots[1], pivots);
            auto third = k == 3 ? rows(pivots[2], pivots) : std::vector<Word>{};
            for (Word a : first) for (Word b : second) {
                std::array<Word, 4> plane{a, b, add(a,b), add(a,neg(b))};
                int fives = 0;
                bool valid = true;
                for (Word v : plane) { if (v.weight() < 5) valid = false; fives += v.weight() == 5; }
                if (!valid) continue;
                if (k == 2) { ++counts[fives]; continue; }
                for (Word c : third) {
                    int n = fives + (c.weight() == 5);
                    bool all = true;
                    for (Word v : plane) {
                        int plus = add(v,c).weight(), minus = add(v,neg(c)).weight();
                        if (plus < 5 || minus < 5) { all = false; break; }
                        n += (plus == 5) + (minus == 5);
                    }
                    if (all) ++counts[n];
                }
            }
        }
        std::cout << "affine_dimension=" << 8-k;
        long long total = 0;
        for (size_t i = 0; i < counts.size(); ++i) if (counts[i]) {
            std::cout << " w5_" << i << '=' << counts[i]; total += counts[i];
        }
        std::cout << " labelled_total=" << total << '\n';
    }
}
