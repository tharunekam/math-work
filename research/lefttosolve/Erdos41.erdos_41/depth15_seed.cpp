#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

namespace {
using Word = std::uint64_t;
constexpr int length = 15;
constexpr int maximum_value = 2800;
constexpr int limbs = (3 * maximum_value) / 64 + 3;

struct State {
    std::array<Word, limbs> triples{};
    std::array<int, length * (length + 1) / 2> pairs{};
    int count = 0;

    bool contains(int n) const { return (triples[n / 64] >> (n % 64)) & 1; }
    void mark(int n) { triples[n / 64] |= Word{1} << (n % 64); }
};

struct Fraction { int p, q; };
bool less(Fraction a, Fraction b) {
    return std::int64_t(a.p) * b.q < std::int64_t(b.p) * a.q;
}

struct Search {
    std::array<State, length + 1> levels;
    std::array<int, length> row{}, best_row{}, caps{};
    std::array<int, 5> fixed{};
    Fraction bound;
    std::uint64_t visited = 0;
    bool improved = false;

    void reset_caps() {
        for (int i = 1; i <= length; ++i) {
            auto ceiling = (std::int64_t(bound.p) * i * i * i - 1) / bound.q;
            if (ceiling > maximum_value) throw std::out_of_range("initial ceiling too high");
            caps[i - 1] = static_cast<int>(ceiling);
        }
    }

    void visit(int k, Fraction attained) {
        ++visited;
        if (k == length) {
            if (less(attained, bound)) {
                int gcd = std::gcd(attained.p, attained.q);
                bound = {attained.p / gcd, attained.q / gcd};
                improved = true;
                best_row = row;
                reset_caps();
            }
            return;
        }
        int low = k ? row[k - 1] + 1 : 0;
        int high = caps[k];
        if (k < static_cast<int>(fixed.size())) {
            low = std::max(low, fixed[k]);
            high = std::min(high, fixed[k]);
        }
        if (low > high) return;

        const State &old = levels[k];
        int first = low / 64, last = high / 64;
        int last_triple = k ? 3 * row[k - 1] : 0;
        std::array<Word, limbs> blocked{};
        for (int j = 0; j < old.count; ++j) {
            int p = old.pairs[j], shift = p % 64;
            int stop = std::min(last, (last_triple - p) / 64);
            for (int w = first; w <= stop; ++w) {
                int index = w + p / 64;
                Word mask = old.triples[index] >> shift;
                if (shift) mask |= old.triples[index + 1] << (64 - shift);
                blocked[w] |= mask;
            }
        }
        int cube = (k + 1) * (k + 1) * (k + 1);
        for (int w = first; w <= last; ++w) {
            Word choices = ~blocked[w];
            if (w == first) choices &= ~Word{0} << (low % 64);
            if (w == last && high % 64 != 63) choices &= (Word{1} << (high % 64 + 1)) - 1;
            while (choices) {
                int x = 64 * w + __builtin_ctzll(choices);
                choices &= choices - 1;
                Fraction term{x, cube};
                Fraction score = less(attained, term) ? term : attained;
                if (!less(score, bound)) continue;
                bool legal = true;
                for (int j = 0; j < k; ++j) if (old.contains(2 * x + row[j])) {
                    legal = false;
                    break;
                }
                if (!legal) continue;
                row[k] = x;
                State &next = levels[k + 1];
                next = old;
                for (int j = 0; j < old.count; ++j) next.mark(x + old.pairs[j]);
                for (int j = 0; j < k; ++j) next.mark(2 * x + row[j]);
                next.mark(3 * x);
                for (int j = 0; j <= k; ++j) next.pairs[next.count++] = x + row[j];
                visit(k + 1, score);
            }
        }
    }
};
}

int main(int argc, char **argv) {
    if (argc != 8) return 2;
    Search search{};
    search.bound = {std::stoi(argv[1]), std::stoi(argv[2])};
    if (search.bound.p <= 0 || search.bound.q <= 0) return 2;
    for (int i = 0; i < 5; ++i) search.fixed[i] = std::stoi(argv[i + 3]);
    if (search.fixed[0] != 0) return 2;
    search.reset_caps();
    search.visit(0, {0, 1});
    std::cout << search.visited << '\n';
    if (search.improved) {
        for (auto a : search.best_row) std::cout << a << ' ';
        std::cout << '\n';
    }
}
