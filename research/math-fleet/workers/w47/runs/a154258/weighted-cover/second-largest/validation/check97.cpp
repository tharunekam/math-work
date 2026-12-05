#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

using std::vector;
using Int = std::uint64_t;
constexpr int unit = 128;
constexpr int rounds = 96;

struct Column {
    int prime;
    vector<unsigned char> residues;
};

struct Audit {
    vector<Column> columns;
    std::ofstream proof;
    int omissions;
    Int nodes = 0, cuts = 0, trials = 0;
    int deepest = 0;

    bool dual_cut(const vector<int>& rows, int depth) {
        const int n = static_cast<int>(rows.size());
        vector<int> weights(n,unit), delta(n);
        const int budget = depth < 3 ? 1 : rounds;
        for (int t = 0; t < budget; ++t) {
            ++trials;
            int bound = omissions * unit;
            std::fill(delta.begin(),delta.end(),1);
            for (int col = depth; col < static_cast<int>(columns.size()); ++col) {
                const auto& c = columns[col];
                std::array<int, 100> h{};
                for (int i = 0; i < n; ++i)
                    h[c.residues[rows[i]]] += weights[i];
                int best = (7*t+col) % c.prime;
                for (int r = 0; r < c.prime; ++r)
                    if (h[r] > h[best]) best = r;
                bound += h[best];
                if (t + 1 < budget)
                    for (int i = 0; i < n; ++i)
                        delta[i] -= c.residues[rows[i]] == best;
            }
            if (std::accumulate(weights.begin(), weights.end(),0) > bound) {
                if (proof.is_open()) {
                    proof.put('L');
                    for (int w : weights) proof.put(static_cast<char>(w));
                }
                ++cuts;
                return true;
            }
            int step = std::max(1,unit / (2 + t / 3));
            for (int i = 0; i < n; ++i)
                weights[i] = std::clamp(weights[i] + step * delta[i], 0, unit);
        }
        return false;
    }

    bool cover(const vector<int>& rows, int depth) {
        ++nodes;
        deepest = std::max(deepest, depth);
        if (rows.size() <= static_cast<unsigned>(omissions)) return true;
        if (depth == static_cast<int>(columns.size())) {
            if (proof.is_open()) proof.put('X');
            return false;
        }
        if (dual_cut(rows, depth)) return false;
        if (proof.is_open()) proof.put('B');
        // Ascending column order, no threshold or candidate classes discarded.
        const auto& c = columns[depth];
        for (int r = 0; r < c.prime; ++r) {
            vector<int> next;
            for (int i : rows)
                if (c.residues[i] != r) next.push_back(i);
            if (cover(next, depth + 1)) return true;
        }
        return false;
    }
};

int main(int argc, char** argv) {
    if (argc != 2 && argc != 3) return 2;
    int parity = std::atoi(argv[1]);
    if (parity != 0 && parity != 1) return 2;
    constexpr Int height = 10000000000000ULL;
    vector<Int> fib{1,2};
    while (fib.back() <= height) fib.push_back(fib.back() + fib[fib.size()-2]);
    std::set<Int> canonical;
    for (Int a : fib) for (Int b : fib) {
        if (a > height || b > (height-a)/b || !(a%2 || b%2)) continue;
        Int shift = a + b*b;
        if (shift%2 != static_cast<unsigned>(parity)) canonical.insert(shift);
    }
    Audit audit;
    if (argc == 3) {
        audit.proof.open(argv[2], std::ios::binary);
        if (!audit.proof) return 2;
    }
    audit.omissions = parity ? 12 : 10;
    for (int p = 3; p <= 97; p += 2) {
        bool prime = true;
        for (int k = 2; k*k <= p; ++k) if (p%k == 0) prime = false;
        if (!prime) continue;
        Column c{p,{}};
        for (Int shift : canonical) c.residues.push_back(shift%p);
        audit.columns.push_back(std::move(c));
    }
    vector<int> rows(canonical.size());
    std::iota(rows.begin(), rows.end(),0);
    bool ok = audit.cover(rows,0);
    std::cout << "{\"parity\":" << parity << ",\"shifts\":" << rows.size()
              << ",\"columns\":" << audit.columns.size() << ",\"free\":" << audit.omissions
              << ",\"cover\":" << (ok ? "true" : "false") << ",\"nodes\":" << audit.nodes
              << ",\"dual_cuts\":" << audit.cuts << ",\"dual_trials\":" << audit.trials
              << ",\"deepest\":" << audit.deepest << "}\n";
}
