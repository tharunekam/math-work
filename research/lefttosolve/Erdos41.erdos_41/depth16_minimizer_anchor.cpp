#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = std::uint64_t;
constexpr int max_rank = 16;
constexpr int max_value = 3000;
constexpr int limbs = 3 * max_value / 64 + 3;

struct State {
    std::array<Word, limbs> triples{};
    std::array<int, max_rank * (max_rank + 1) / 2> pairs{};
    int count = 0;

    bool contains(int sum) const { return (triples[sum / 64] >> (sum % 64)) & 1; }
    void mark(int sum) { triples[sum / 64] |= Word{1} << (sum % 64); }
};

struct Search {
    int n, p, q, anchor_rank, anchor, second;
    bool stop_on_solution;
    std::vector<int> fixed_prefix;
    std::vector<std::array<int, max_rank>> witnesses;
    std::array<State, max_rank + 1> levels{};
    std::array<int, max_rank> row{}, selected{}, first_witness{};
    std::array<std::uint64_t, max_rank + 1> nodes{};
    std::uint64_t solutions = 0;

    int cap(int rank) const {
        return static_cast<int>(std::int64_t(p) * rank * rank * rank / q);
    }

    void visit(int k) {
        ++nodes[k];
        if (k == n) {
            if (solutions++ == 0) first_witness = row;
            witnesses.push_back(row);
            return;
        }
        // Insertion order starts with zero and the future equality anchor.
        const int rank = k < anchor_rank ? k : k + 1;
        int lo = row[rank - 2] + 1;
        int hi = cap(rank);
        if (rank < anchor_rank) hi = std::min(hi, anchor - (anchor_rank - rank));
        if (rank == 2 && second >= 0) {
            lo = std::max(lo, second);
            hi = std::min(hi, second);
        }
        if (rank >= 2 && static_cast<size_t>(rank-2) < fixed_prefix.size()) {
            lo = std::max(lo, fixed_prefix[rank-2]);
            hi = std::min(hi, fixed_prefix[rank-2]);
        }
        if (lo > hi) return;
        const State &old = levels[k];
        const int old_max = std::max(anchor, row[rank - 2]);
        const int first_word = lo / 64, last_word = hi / 64;
        std::array<Word, limbs> blocked{};
        for (int j = 0; j < old.count; ++j) {
            const int pair = old.pairs[j], shift = pair % 64;
            const int stop = std::min(last_word, (3 * old_max - pair) / 64);
            for (int w = first_word; w <= stop; ++w) {
                const int source = w + pair / 64;
                Word mask = old.triples[source] >> shift;
                if (shift) mask |= old.triples[source + 1] << (64 - shift);
                blocked[w] |= mask;
            }
        }
        for (int w = first_word; w <= last_word; ++w) {
            Word choices = ~blocked[w];
            if (w == first_word) choices &= ~Word{0} << (lo % 64);
            if (w == last_word && hi % 64 != 63)
                choices &= (Word{1} << (hi % 64 + 1)) - 1;
            while (choices) {
                const int x = 64 * w + __builtin_ctzll(choices);
                choices &= choices - 1;
                // The three-copy test matters while x is below the anchor.
                if (old.contains(3 * x)) continue;
                bool clear = true;
                for (int j = 0; j < k; ++j) {
                    if (old.contains(2 * x + selected[j])) {
                        clear = false;
                        break;
                    }
                }
                if (!clear) continue;
                State &next = levels[k + 1];
                next = old;
                for (int j = 0; j < old.count; ++j) next.mark(x + old.pairs[j]);
                for (int j = 0; j < k; ++j) next.mark(2 * x + selected[j]);
                next.mark(3 * x);
                for (int j = 0; j < k; ++j) next.pairs[next.count++] = x + selected[j];
                next.pairs[next.count++] = 2 * x;
                row[rank - 1] = x;
                selected[k] = x;
                visit(k + 1);
                if (stop_on_solution && solutions) return;
            }
        }
    }

    void run() {
        if (n < 3 || n > max_rank || q <= 0 || p <= 0 || anchor_rank < 3 ||
            anchor_rank > n || anchor < anchor_rank - 1 || anchor > cap(anchor_rank) ||
            cap(n) > max_value)
            throw std::invalid_argument("invalid size, threshold, or fixed anchor");
        row[0] = selected[0] = 0;
        row[anchor_rank - 1] = selected[1] = anchor;
        State &initial = levels[2];
        for (int k = 0; k <= 3; ++k) initial.mark(k * anchor);
        for (int k = 0; k <= 2; ++k) initial.pairs[initial.count++] = k * anchor;
        visit(2);
    }
};

template <class T, size_t Size> void json_array(const std::array<T, Size> &v, int n) {
    std::cout << '[';
    for (int i = 0; i < n; ++i) {
        if (i) std::cout << ',';
        std::cout << v[i];
    }
    std::cout << ']';
}
}

int main(int argc, char **argv) {
    if (argc < 8 || argc > 12) return 2;
    Search s{std::stoi(argv[1]),std::stoi(argv[2]),std::stoi(argv[3]),std::stoi(argv[4]),
             std::stoi(argv[5]),std::stoi(argv[6]),std::stoi(argv[7]) != 0};
    for (int i=8;i<argc;i++) s.fixed_prefix.push_back(std::stoi(argv[i]));
    s.run();
    std::cout << "{\"n\":" << s.n << ",\"p\":" << s.p << ",\"q\":" << s.q
              << ",\"anchor_rank\":" << s.anchor_rank << ",\"anchor\":" << s.anchor
              << ",\"second\":" << s.second << ",\"stop_on_solution\":" << int(s.stop_on_solution)
              << ",\"nodes\":";
    json_array(s.nodes,s.n + 1);
    std::cout << ",\"solutions\":" << s.solutions << ",\"first_witness\":";
    if (s.solutions) json_array(s.first_witness,s.n); else std::cout << "null";
    std::cout << ",\"rows\":[";
    for (size_t i=0;i<s.witnesses.size();i++) {
        if (i) std::cout << ',';
        json_array(s.witnesses[i],s.n);
    }
    std::cout << "]}\n";
}
