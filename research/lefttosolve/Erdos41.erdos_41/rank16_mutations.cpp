#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

constexpr int rank_count = 16;
constexpr int max_atom = 3000;
constexpr int sum_words = (3 * max_atom) / 64 + 2;
using Word = std::uint64_t;
using Row = std::array<int, rank_count>;

struct SumState {
    std::array<Word, sum_words> triples{};
    std::vector<int> atoms, pairs;

    bool hit(int value) const {
        return (triples[value / 64] >> (value % 64)) & Word(1);
    }
    void mark(int value) {
        triples[value / 64] |= Word(1) << (value % 64);
    }
    bool accepts(int x) const {
        if (hit(3 * x)) return false;
        for (int a : atoms) if (hit(2 * x + a)) return false;
        for (int ab : pairs) if (hit(x + ab)) return false;
        return true;
    }
    void add(int x) {
        for (int ab : pairs) mark(x + ab);
        for (int a : atoms) mark(2 * x + a);
        mark(3 * x);
        for (int a : atoms) pairs.push_back(x + a);
        pairs.push_back(2 * x);
        atoms.push_back(x);
    }
};

struct Neighborhood {
    Row reference{}, caps{};
    std::array<bool, max_atom + 1> original{};
    std::array<std::uint64_t, rank_count + 1> visits{};
    int numerator, denominator, width, start_mask, stop_mask;
    std::uint64_t seeds = 0, solutions = 0;
    Row best{};
    int best_num, best_den;

    // New atoms are inserted in ascending order after the frozen core has
    // been installed. If k further atoms must fit below a deadline H,
    // their smallest is at most H-k+1.
    int upper(const SumState& state, int left, int low) const {
        int cap = caps.back();
        for (int j = 0; j < rank_count; ++j) {
            int have = 0;
            for (int a : state.atoms) have += a <= caps[j];
            const int needed = j + 1 - have;
            if (needed > left) return low - 1;
            if (needed > 0) cap = std::min(cap, caps[j] - needed + 1);
        }
        return cap;
    }

    void visit(const SumState& state, int left, int low) {
        ++visits[width - left];
        if (!left) {
            Row row{};
            std::copy(state.atoms.begin(), state.atoms.end(), row.begin());
            std::sort(row.begin(), row.end());
            for (int j = 0; j < rank_count; ++j) if (row[j] > caps[j]) return;
            ++solutions;
            int num = 0, den = 1;
            for (int j = 1; j <= rank_count; ++j) {
                int cube = j*j*j;
                if (1LL*row[j-1]*den > 1LL*num*cube) {num = row[j-1]; den = cube;}
            }
            if (1LL*num*best_den < 1LL*best_num*den) {
                int g = std::gcd(num, den);
                best_num = num/g; best_den = den/g; best = row;
                std::cout << "witness " << best_num << ' ' << best_den;
                for (int a : best) std::cout << ' ' << a;
                std::cout << std::endl;
            }
            return;
        }
        const int high = upper(state, left, low);
        for (int x = low; x <= high; ++x) {
            if (original[x] || !state.accepts(x)) continue;
            SumState next = state;
            next.add(x);
            visit(next, left - 1, x + 1);
        }
    }

    void run() {
        for (int j = 1; j <= rank_count; ++j) {
            caps[j-1] = (1LL*numerator*j*j*j - 1) / denominator;
        }
        if (caps.back() > max_atom || reference.front() != 0) throw std::runtime_error("range");
        SumState check{};
        for (int a : reference) {
            if (a < 0 || a > max_atom || original[a] || !check.accepts(a)) throw std::runtime_error("bad reference row");
            original[a] = true; check.add(a);
        }
        if (!std::is_sorted(reference.begin(), reference.end())) throw std::runtime_error("unsorted reference");
        best_num = numerator; best_den = denominator;
        for (int mask = start_mask; mask < stop_mask; ++mask) {
            if ((mask & 1) || __builtin_popcount(unsigned(mask)) != width) continue;
            ++seeds;
            SumState state{};
            for (int j = 0; j < rank_count; ++j) if (!(mask & (1 << j))) state.add(reference[j]);
            visit(state, width, 1);
        }
        std::cout << "summary " << seeds << ' ' << solutions;
        for (int j = 0; j <= width; ++j) std::cout << ' ' << visits[j];
        std::cout << std::endl;
    }
};

int main(int argc, char** argv) {
    if (argc != 6 + rank_count) return 2;
    Neighborhood search{};
    search.numerator = std::stoi(argv[1]); search.denominator = std::stoi(argv[2]);
    search.width = std::stoi(argv[3]); search.start_mask = std::stoi(argv[4]); search.stop_mask = std::stoi(argv[5]);
    if (search.numerator <= 0 || search.denominator <= 0 || search.width < 1 || search.width >= rank_count ||
        search.start_mask < 0 || search.stop_mask > (1 << rank_count) || search.start_mask > search.stop_mask) return 2;
    for (int j = 0; j < rank_count; ++j) search.reference[j] = std::stoi(argv[6+j]);
    search.run();
}
