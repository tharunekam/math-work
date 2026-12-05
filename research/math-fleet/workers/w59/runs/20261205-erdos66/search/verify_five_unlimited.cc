// Independent H4382 five-deletion verifier. Every optional insertion is allowed.
// c++ -O3 -std=c++20 verify_five_unlimited.cc -o verify_five_unlimited
// ./verify_five_unlimited [first_core past_last_core [survivors.tsv]] < 4382.in
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

namespace {
constexpr int H = 4382;
constexpr int first = 64;
using Bits = std::bitset<H + 1>;
using Rows = std::array<int, H + 1>;
using Four = std::array<int, 4>;
constexpr int donor_size = 346;
using DonorMask = std::bitset<donor_size>;
struct FreePoints { Bits forward, reverse; };
struct CoreRange { int begin, end; };
std::array<int, H+1> index_of;
std::array<DonorMask, H+1> partner_mask;
std::array<std::vector<int>, H> possible_blockers;
std::ofstream survivor_file;
std::uint64_t represented = 0, root_rows = 0;

Rows lower{}, upper{}, donor_rows{};
Bits donor;
std::vector<int> points;
std::uint64_t cases = 0, root_prunes = 0, nodes = 0, feasible = 0;
int max_free = 0;

// Count the extra ordered pairs on a row if every free point is present.
// Mixed pairs contribute 2; a free-free pair is encountered in both
// directions, or once on the diagonal.
int maximum_row(int n, int base_count, const Bits &base, const Bits &free,
                const std::vector<int> &variables) {
    int total = base_count;
    for (int x : variables) {
        if (x > n) break;
        if (free[x]) total += 2 * base[n - x] + free[n - x];
    }
    return total;
}

bool solve(const Rows &count, const Bits &base, Bits free,
           const std::vector<int> &variables, const std::vector<int> &deficits) {
    ++nodes;
    int branch = -1;
    for (int n : deficits) {
        if (count[n] >= lower[n]) continue;
        if (maximum_row(n, count[n], base, free, variables) < lower[n]) {
            return false;
        }
        if (branch < 0) {
            for (int x : variables) {
                if (x > n) break;
                if (free[x] && (base[n - x] || free[n - x])) {
                    branch = x;
                    break;
                }
            }
        }
    }
    if (branch < 0) return true;  // The base itself meets every lower bound.
    free.reset(branch);
    if (solve(count, base, free, variables, deficits)) return true;
    Rows next = count;
    for (int n = first; n <= H; ++n) {
        if (n >= branch)
            next[n] += 2 * base[n - branch] + (n == 2 * branch);
        if (next[n] > upper[n]) return false;
    }
    Bits extended = base;
    extended.set(branch);
    return solve(next, extended, free, variables, deficits);
}

// For a potential insertion x, compute *all* fifth deletions that make it
// individually legal. Only ceilings already exceeded by donor + x can block.
// Removing t from base + x lowers a row by one on the diagonal and two
// off it. The mask of valid t is the intersection of these exact conditions.
void eligible_by_deletion(const Four &deleted, const Bits &base, const Rows &count,
                          FreePoints &common, std::array<FreePoints, donor_size> &special) {
    auto blockers = partner_mask;
    DonorMask active;
    for (int i = 0; i < donor_size; ++i)
        if (base[points[i]]) active.set(i);
    for (int d : deleted) {
        for (int i = 0; i < donor_size; ++i)
            if (d + points[i] <= H) blockers[d + points[i]].reset(i);
    }
    for (int x = 0; x < H; ++x) {
        if (donor[x]) continue;
        auto possible = active;
        bool unrestricted = true;
        for (int n : possible_blockers[x]) {
            const int y = n - x;
            const bool has_partner = y >= 0 && base[y];
            const int excess = count[n] + 2 * has_partner + (y == x) - upper[n];
            if (excess <= 0) continue;
            unrestricted = false;
            auto repairs = blockers[n];
            if (has_partner) repairs.set(index_of[y]);
            if (excess == 2 && n % 2 == 0 && index_of[n / 2] >= 0)
                repairs.reset(index_of[n / 2]);
            possible &= repairs;
            if (possible.none()) break;
        }
        if (unrestricted) {
            common.forward.set(x);
            common.reverse.set(H-x);
        } else if (possible.any()) {
            for (int i = 0; i < donor_size; ++i) {
                if (!possible[i]) continue;
                special[i].forward.set(x);
                special[i].reverse.set(H-x);
            }
        }
    }
}

// Each five-point set that breaks four pairs has at most five presentations.
// If t is not a seam endpoint its presentation is forced. If one pair loses
// both endpoints, choose the greater endpoint as t. With five broken pairs
// choose the greatest of all five deleted points.
bool canonical(const Four &deleted, int t) {
    if (!donor[H-t]) return true;
    if (std::find(deleted.begin(), deleted.end(), H-t) != deleted.end()) return t > H-t;
    return t > *std::max_element(deleted.begin(), deleted.end());
}

void verify(const Four &deleted) {
    Bits base = donor, reverse;
    for (int x : deleted) base.reset(x);
    for (int y : points)
        if (base[y]) reverse.set(H-y);
    Rows count = donor_rows;
    for (int x : deleted) {
        for (int y : points) {
            if (x+y <= H) count[x+y] -= base[y] ? 2 : 1;
        }
    }
    std::vector<int> deficits;
    for (int n = first; n <= H; ++n)
        if (count[n] < lower[n]) deficits.push_back(n);
    FreePoints common;
    std::array<FreePoints, donor_size> special{};
    eligible_by_deletion(deleted, base, count, common, special);
    for (int i = 0; i < donor_size; ++i) {
        int t = points[i];
        if (!base[t]) continue;
        ++represented;
        if (!canonical(deleted, t)) continue;
        ++cases;
        const Bits free = common.forward | special[i].forward;
        max_free = std::max(max_free, static_cast<int>(free.count()));
        Bits possible = base | free;
        possible.reset(t);
        Bits reflected = reverse | common.reverse | special[i].reverse;
        reflected.reset(H-t);
        auto unreachable = [&](int n) {
            ++root_rows;
            return (possible & (reflected >> (H-n))).count() < static_cast<unsigned>(lower[n]);
        };
        // These rows already needed insertions before the fifth deletion.
        if (std::any_of(deficits.begin(), deficits.end(), unreachable)) {
            ++root_prunes;
            continue;
        }
        // Any newly deficient row must have lost a pair (t,y).
        bool excluded = false;
        for (int y : points) {
            if (!base[y]) continue;
            int n = t + y;
            if (first <= n && n <= H && count[n] - (t == y ? 1 : 2) < lower[n]
                && unreachable(n)) {
                excluded = true;
                break;
            }
        }
        if (excluded) {
            ++root_prunes;
            continue;
        }
        if (survivor_file.is_open()) {
            std::array<int,5> sorted{deleted[0],deleted[1],deleted[2],deleted[3],t};
            std::sort(sorted.begin(), sorted.end());
            for (int x : sorted) survivor_file << x << '\t';
            survivor_file << free.count() << '\n';
        }
        Rows true_count = count;
        for (int y : points)
            if (base[y] && t+y <= H) true_count[t+y] -= t == y ? 1 : 2;
        auto fixed = base;
        fixed.reset(t);
        std::vector<int> variables, all_deficits;
        for (int x = 0; x < H; ++x)
            if (free[x]) variables.push_back(x);
        for (int n = first; n <= H; ++n)
            if (true_count[n] < lower[n]) all_deficits.push_back(n);
        if (solve(true_count, fixed, free, variables, all_deficits)) {
            ++feasible;
            std::cout << "feasible deleting";
            for (int d : deleted) std::cout << ' ' << d;
            std::cout << ' ' << t << '\n';
        }
    }
}
} // namespace

int main(int argc, char **argv) {
    CoreRange range{0,77520};
    if (argc == 3 || argc == 4) range = {std::stoi(argv[1]),std::stoi(argv[2])};
    else if (argc != 1) return 2;
    if (argc == 4) {
        survivor_file.open(argv[3]);
        if (!survivor_file) return 2;
        survivor_file << "d1\td2\td3\td4\td5\teligible_insertions\n";
    }
    if (range.begin < 0 || range.end > 77520 || range.end <= range.begin) return 2;
    index_of.fill(-1);
    int horizon, size;
    if (!(std::cin >> horizon >> size) || horizon != H || size != donor_size) return 2;
    for (int i = 0; i < size; ++i) {
        int x;
        if (!(std::cin >> x) || x < 0 || x >= H || donor[x]) return 2;
        index_of[x] = i;
        donor.set(x);
        points.push_back(x);
    }
    for (int x : points)
        for (int y : points)
            if (x + y <= H) {
                ++donor_rows[x+y];
                partner_mask[x+y].set(index_of[x]);
            }
    for (int n = first; n <= H; ++n) {
        int k = std::bit_width(static_cast<unsigned>(n + 1)) - 1;
        int r = 0;
        while (r * r < k) ++r;
        lower[n] = 2 * (k - r);
        upper[n] = 2 * (k + r);
        if (n < H && (donor_rows[n] < lower[n] || donor_rows[n] > upper[n])) return 2;
    }
    if (donor[H / 2] || donor_rows[H] != upper[H] + 8) return 2;
    std::vector<std::array<int, 2>> pairs;
    for (int x = 1; 2 * x < H; ++x)
        if (donor[x] && donor[H - x]) pairs.push_back({x, H - x});
    if (donor_rows[H] != 2 * static_cast<int>(pairs.size())) return 2;
    for (int x = 0; x < H; ++x) {
        if (donor[x]) continue;
        for (int n = first; n <= H; ++n) {
            int y = n-x;
            int gain = 2 * (y >= 0 && donor[y]) + (y == x);
            if (donor_rows[n] + gain > upper[n]) possible_blockers[x].push_back(n);
        }
    }
    int core = 0;
    const int size_pairs = static_cast<int>(pairs.size());
    for (int a = 0; a < size_pairs; ++a)
        for (int b = a + 1; b < size_pairs; ++b)
            for (int c = b + 1; c < size_pairs; ++c)
                for (int d = c + 1; d < size_pairs; ++d)
                    for (int mask = 0; mask < 16; ++mask, ++core) {
                        if (core < range.begin || core >= range.end) continue;
                        verify({pairs[a][mask & 1], pairs[b][(mask >> 1) & 1],
                                pairs[c][(mask >> 2) & 1], pairs[d][mask >> 3]});
                    }
    std::cout << "core range [" << range.begin << ',' << range.end << "), presentations " << represented
              << ", distinct five-deletion sets " << cases << ", maximum singleton candidates " << max_free
              << ", excluded by maximal superset " << root_prunes << ", maximum-row tests " << root_rows
              << ", Boolean search states " << nodes << ", feasible " << feasible << '\n';
    if (survivor_file.is_open()) {
        survivor_file.close();
        if (!survivor_file) return 2;
    }
    if (core != 77520 || represented != 342ULL*(range.end-range.begin)) return 2;
    if (range.begin == 0 && range.end == 77520 && cases != 24372288) return 2;
    return feasible == 0 ? 0 : 1;
}
