// Independent full-period enumeration of odd residues; intentionally no gap-lift recurrence.
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <vector>

using Word = std::uint64_t;
constexpr std::array<int, 10> primes{2, 3, 5, 7, 11, 13, 17, 19, 23, 29};

template <int P> std::array<Word, P> make_masks() {
    std::array<Word, P> masks{};
    for (int i = 0; i < P; ++i)
        for (int j = 0; j < 64; ++j)
            if ((128*i + 2*j + 1) % P != 0) masks[i] |= Word{1} << j;
    return masks;
}

int main() {
    const auto m17 = make_masks<17>();
    const auto m19 = make_masks<19>();
    const auto m23 = make_masks<23>();
    const auto m29 = make_masks<29>();
    constexpr int small = 3 * 5 * 7 * 11 * 13;
    std::vector<Word> base(small);
    for (int i = 0; i < small; ++i)
        for (int j = 0; j < 64; ++j)
            if (std::gcd(128*i + 2*j + 1, small) == 1) base[i] |= Word{1} << j;

    std::cout << "x,span,gap,count\n";
    for (int x : {13, 17, 19, 23, 29}) {
        Word period = 1;
        for (int p : primes) if (p <= x) period *= p;
        Word previous = 0, penultimate = 0, second = 0;
        std::vector<Word> singles, pairs;
        auto record = [](std::vector<Word> &counts, Word g) {
            if (g >= counts.size()) counts.resize(g+1);
            ++counts[g];
        };
        const Word odds = period / 2;
        for (Word i = 0; 64*i < odds; ++i) {
            Word units = base[i % small];
            if (x >= 17) units &= m17[i % 17];
            if (x >= 19) units &= m19[i % 19];
            if (x >= 23) units &= m23[i % 23];
            if (x >= 29) units &= m29[i % 29];
            if (odds - 64*i < 64) units &= (Word{1} << (odds - 64*i)) - 1;
            while (units != 0) {
                const Word n = 128*i + 2*std::countr_zero(units) + 1;
                if (previous != 0) record(singles, n - previous);
                if (penultimate != 0) record(pairs, n - penultimate);
                if (previous == 1) second = n;
                penultimate = previous;
                previous = n;
                units &= units-1;
            }
        }
        record(singles, period + 1 - previous);
        record(pairs, period + 1 - penultimate);
        record(pairs, period + second - previous);
        for (int span = 1; span <= 2; ++span) {
            const auto &counts = span == 1 ? singles : pairs;
            for (std::size_t g = 1; g < counts.size(); ++g)
                if (counts[g]) std::cout << x << ',' << span << ',' << g << ',' << counts[g] << '\n';
        }
    }
}
