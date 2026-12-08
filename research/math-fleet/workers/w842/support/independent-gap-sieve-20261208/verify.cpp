// Independent replay of the affine-plane divisor certificate, using a two-prime
// Chinese remainder sieve and rolling 64-bit masks for other prime moduli.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using Integer = std::int64_t;
using Bits = std::uint64_t;
struct Palette {
    int anchors;
    std::vector<Integer> cap;
};
struct Filter {
    const Palette *palette;
    std::vector<int> missing;
    std::vector<Bits> masks;
};

// Smallest prime factor for every integer through the top target. A useful L
// has the form d * R with d = 1, 2 or 3 and R free of primes <= the anchor size.
std::vector<int> smallest_factors(int top) {
    std::vector<int> factor(top + 1);
    for (int p = 2; p <= top; ++p) {
        if (factor[p]) continue;
        factor[p] = p;
        if (Integer(p) * p > top) continue;
        for (int k = p * p; k <= top; k += p)
            if (!factor[k]) factor[k] = p;
    }
    return factor;
}

std::vector<Palette> build_palettes(int lower, int upper, const std::vector<int>& factor) {
    std::vector<Palette> palettes;
    for (int a = 200; a <= 1200; ++a) {
        int q = (upper - 3) / (a + 1);
        while (q >= 2 && factor[q] != q) --q;
        if (q < 2) continue;
        const int lo = upper - q - 2, hi = lower - 2;
        if (lo > hi) continue;
        if (Integer(a) * q >= lo) throw std::logic_error("anchor/field margin");
        Palette palette{a, std::vector<Integer>(a)};
        for (int d : {1, 2, 3}) {
            // Enumerating R independently reconstructs all permitted L=d*R.
            for (int r = (lo + d - 1) / d; r <= hi / d; ++r) {
                if (factor[r] <= a) continue;
                const Integer L = Integer(d) * r;
                const Integer bound = std::min(Integer(a) * q * q - L,
                                               (Integer(a) * L - 1) / d - L);
                auto &cap = palette.cap[(a - L % a) % a];
                cap = std::max(cap, bound);
            }
        }
        palettes.push_back(std::move(palette));
    }
    return palettes;
}

// Test every positive g=3*h in (low,high]. For a fixed residue of h, if the
// bound reaches high, the entire residue class is certified at once.
bool verify_band(const std::vector<Palette>& palettes, const std::vector<int>& factor,
                 Integer low, Integer high, Integer& checked, Integer& uncovered) {
    std::vector<Filter> filters;
    for (const auto &p : palettes) {
        if (factor[p.anchors] != p.anchors) continue;
        Filter f{&p, {}, {}};
        for (int h = 0; h < p.anchors; ++h)
            if (p.cap[3 * h % p.anchors] < high) f.missing.push_back(h);
        if (f.missing.empty()) return true;
        if (static_cast<int>(f.missing.size()) < p.anchors) filters.push_back(std::move(f));
    }
    std::sort(filters.begin(), filters.end(), [](const Filter& x, const Filter& y) {
        return x.missing.size() * y.palette->anchors < y.missing.size() * x.palette->anchors;
    });
    if (filters.size() < 2) throw std::logic_error("too few prime filters");
    const int a = filters[0].palette->anchors, b = filters[1].palette->anchors, step = a * b;
    int inverse = 1;
    while ((a * inverse) % b != 1) ++inverse;
    const auto mask_count = std::min<std::size_t>(filters.size(), 16);
    for (std::size_t idx = 2; idx < mask_count; ++idx) {
        auto &filter = filters[idx];
        const int p = filter.palette->anchors;
        filter.masks.resize(p);
        for (int i = 0; i < p; ++i) {
            Bits mask = 0;
            int residue = 3 * i % p;
            const int delta = 3 * step % p;
            for (int bit = 0; bit < 64; ++bit) {
                if (filter.palette->cap[residue] < high) mask |= Bits(1) << bit;
                residue += delta;
                if (residue >= p) residue -= p;
            }
            filter.masks[i] = mask;
        }
    }
    const Integer first = low / 3 + 1, last = high / 3;
    for (int x : filters[0].missing) for (int y : filters[1].missing) {
        const int k = (((y - x) % b + b) * inverse) % b;
        const Integer h0 = x + a * k;
        const Integer first_hit = h0 + ((first - h0 + step - 1) / step) * step;
        for (Integer h = first_hit; h <= last; h += Integer(64) * step) {
            const Integer valid = std::min<Integer>(64, 1 + (last - h) / step);
            Bits survivors = valid == 64 ? ~Bits(0) : (Bits(1) << valid) - 1;
            for (std::size_t i = 2; survivors && i < mask_count; ++i)
                survivors &= filters[i].masks[h % filters[i].palette->anchors];
            while (survivors) {
                const Integer g = 3 * (h + Integer(__builtin_ctzll(survivors)) * step);
                const bool found = std::any_of(palettes.begin(), palettes.end(), [g](const auto& p) {
                    return p.cap[g % p.anchors] >= g;
                });
                if (!found) { uncovered = g; return false; }
                ++checked;
                survivors &= survivors - 1;
            }
        }
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc != 4) return 2;
    const int top = std::stoi(argv[1]), bottom = std::stoi(argv[2]), width = std::stoi(argv[3]);
    if (!(1049418 <= bottom && bottom <= top && top < 4499059 && width >= 1800)) return 2;
    const auto factor = smallest_factors(top);
    std::cout << "upper,lower,bands,remaining_gaps_checked\n";
    for (int upper = top; upper >= bottom;) {
        const int lower = std::max(bottom, upper - upper / width);
        const auto palettes = build_palettes(lower, upper, factor);
        const Integer low = Integer(199) * lower, high = Integer(511) * upper;
        const Integer span = (high - low + 9) / 10;
        Integer checked = 0, missed = 0;
        int bands = 0;
        for (Integer g = low; g < high; g += span) {
            if (!verify_band(palettes, factor, g, std::min(high, g + span), checked, missed)) {
                std::cerr << "uncovered gap " << missed << " in targets " << lower << ".." << upper << '\n';
                return 1;
            }
            ++bands;
        }
        std::cout << upper << ',' << lower << ',' << bands << ',' << checked << '\n';
        upper = lower - 1;
    }
}
