// Grow a controlled packing only if every remaining pair still has a compatible six-block.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using Row = std::array<int, 6>;
constexpr Mask Outside = (Mask(1) << 53) - 1;
Mask bit(int p) { return Mask(1) << (p - 14); }
int lowest(Mask mask) { return 14 + std::countr_zero(mask); }

struct Available {
    std::array<Mask, 67> adjacent{}; // Only outside neighbors on each point's line in the graph.
    std::array<int, 67> capacity{};
    std::array<int, 14> tangent_left{};
    int exterior_left = 26;
    Available() {
        adjacent.fill(Outside);
        for (int p = 14; p <= 66; ++p) adjacent[p] ^= bit(p);
        tangent_left.fill(7);
    }
    bool insert(Row row, bool secant = false) {
        std::sort(row.begin(), row.end());
        int inner = std::count_if(row.begin(), row.end(), [](int x) { return x <= 13; });
        bool exterior = !inner;
        if (exterior && !exterior_left) return false;
        if (inner == 1 && !tangent_left[row[0]]) return false;
        Mask ext = 0;
        for (int i = 0; i < 6; ++i) {
            int p = row[i];
            if (exterior && !capacity[p]) return false;
            if (p >= 14) ext |= bit(p);
            for (int j = i + 1; j < 6; ++j) {
                int q = row[j];
                if (q >= 14 && !(adjacent[p] & bit(q))) return false;
            }
        }
        if (exterior) {
            for (int p = 14; p <= 66; ++p) if (capacity[p] == exterior_left && !(ext & bit(p))) return false;
            --exterior_left;
        }
        if (inner == 1) --tangent_left[row[0]];
        for (int p : row) {
            adjacent[p] &= ~ext;
            if (p >= 14 && secant) capacity[p] += 2;
            if (exterior) --capacity[p];
        }
        return true;
    }
    bool clique(Mask mask, int need, Mask &chosen) const {
        if (!need) { chosen = 0; return true; }
        while (std::popcount(mask) >= need) {
            int p = lowest(mask);
            mask &= mask - 1;
            if (clique(mask & adjacent[p], need - 1, chosen)) { chosen |= bit(p); return true; }
        }
        return false;
    }
    bool support_all(std::ostream *out = nullptr) const {
        Mask ext_allowed = 0, mandated = 0;
        for (int p = 14; p <= 66; ++p) {
            if (capacity[p]) ext_allowed |= bit(p);
            if (exterior_left && capacity[p] == exterior_left) mandated |= bit(p);
        }
        auto witness = [&](int p, int q, int x, Mask neighbors, Mask base, int need) {
            if (!x) {
                Mask forced = mandated & ~base;
                if (forced & ~neighbors || std::popcount(forced) > need) return false;
                while (forced) {
                    int u = lowest(forced);
                    forced &= forced - 1;
                    if (forced & ~adjacent[u]) return false;
                    base |= bit(u);
                    neighbors &= adjacent[u];
                    --need;
                }
            }
            Mask added = 0;
            if (!clique(neighbors, need, added)) return false;
            if (out) {
                *out << p << ' ' << q;
                if (x) *out << ' ' << x;
                for (Mask m = base | added; m; m &= m - 1) *out << ' ' << lowest(m);
                *out << '\n';
            }
            return true;
        };
        for (int p = 1; p <= 66; ++p) {
            Mask after = p <= 13 ? Outside : Outside & ~(bit(p) | (bit(p) - 1));
            for (Mask available = adjacent[p] & after; available; available &= available - 1) {
                int q = lowest(available);
                if (p <= 13) {
                    if (!tangent_left[p] || !witness(p, q, p, adjacent[p] & adjacent[q], bit(q), 4)) return false;
                    continue;
                }
                Mask both = adjacent[p] & adjacent[q];
                Mask pair = bit(p) | bit(q);
                if (exterior_left && !(pair & ~ext_allowed) && witness(p, q, 0, both & ext_allowed, pair, 4)) continue;
                bool covered = false;
                for (int x = 1; x <= 13; ++x) {
                    if (!tangent_left[x] || (pair & ~adjacent[x])) continue;
                    if (witness(p, q, x, both & adjacent[x], pair, 3)) { covered = true; break; }
                }
                if (!covered) return false;
            }
        }
        return true;
    }
};

#ifndef SUPPORTED_LIBRARY
int main(int argc, char **argv) {
    if (argc != 5) return 2;
    std::mt19937_64 rng(std::stoul(argv[1]));
    std::ifstream input(argv[2]);
    int rounds = std::stoi(argv[3]);
    std::string prefix = argv[4];
    std::array<Row, 143> table{};
    Available seed;
    for (int i = 0; i < 143; ++i) {
        for (int &p : table[i]) { input >> p; assert(input && p >= 1 && p <= 66); }
        if (i < 26) assert(seed.insert(table[i], true));
    }
    assert(seed.support_all());
    std::vector<int> movable(117);
    std::iota(movable.begin(), movable.end(), 26);
    int best = 0;
    for (int attempt = 0; attempt < rounds; ++attempt) {
        std::shuffle(movable.begin(), movable.end(), rng);
        auto state = seed;
        std::vector<int> chosen;
        for (int i : movable) {
            auto next = state;
            if (next.insert(table[i]) && next.support_all()) {
                chosen.push_back(i);
                state = next;
            }
        }
        int count = 26 + int(chosen.size());
        if (count <= best) continue;
        best = count;
        std::string base = prefix + '-' + std::to_string(count);
        std::ofstream rows(base + ".ids"), supports(base + ".supports");
        for (int i = 0; i < 26; ++i) rows << i + 1 << '\n';
        std::sort(chosen.begin(), chosen.end());
        for (int i : chosen) rows << i + 1 << '\n';
        assert(state.support_all(&supports));
        std::cout << attempt << ' ' << count << ' ' << 2145 - 15 * count << '\n' << std::flush;
    }
}

#endif
