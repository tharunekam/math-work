// Independent verification of all four-deletion repairs of the 4382 donor.
// Compile: c++ -O3 -std=c++20 verify_four_unlimited.cc -o verify_four_unlimited
// Run: ./verify_four_unlimited < 4382.in
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <iostream>
#include <vector>

namespace {
constexpr int H = 4382;
constexpr int first = 64;
using Bits = std::bitset<H + 1>;
using Rows = std::array<int, H + 1>;
using Four = std::array<int, 4>;

Rows lower{}, upper{}, donor_rows{};
Bits donor;
std::vector<int> points;
std::uint64_t cases = 0, root_prunes = 0, nodes = 0, feasible = 0;
int max_free = 0;

// For a given admissible base, every further point must be individually legal.
// A row with slack zero rules out a new diagonal. A row with slack 0 or 1
// rules out any new ordered pair with a point already in the base.
Bits eligible(const Rows &count, const Bits &base) {
    Bits tight, forbidden = donor;
    for (int n = first; n <= H; ++n) {
        const int slack = upper[n] - count[n];
        tight[n] = slack < 2;
        if (slack == 0 && n % 2 == 0) forbidden.set(n / 2);
    }
    for (int y : points)
        if (base[y]) forbidden |= tight >> y;
    forbidden.set(H);
    return ~forbidden;
}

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
           const std::vector<int> &variables, const std::vector<int> &deficits,
           int depth = 0) {
    ++nodes;
    int branch = -1;
    for (int n : deficits) {
        if (count[n] >= lower[n]) continue;
        if (maximum_row(n, count[n], base, free, variables) < lower[n]) {
            if (depth == 0) ++root_prunes;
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
    if (depth == 0) {
        std::cout << "maximal superset reaches all floors after deleting";
        for (int x : points)
            if (!base[x]) std::cout << ' ' << x;
        std::cout << " (" << variables.size() << " candidates)\n";
    }
    if (branch < 0) return true;  // The base itself meets every lower bound.
    free.reset(branch);
    if (solve(count, base, free, variables, deficits, depth + 1)) return true;
    Rows next = count;
    for (int n = first; n <= H; ++n) {
        if (n >= branch)
            next[n] += 2 * base[n - branch] + (n == 2 * branch);
        if (next[n] > upper[n]) return false;
    }
    Bits extended = base;
    extended.set(branch);
    return solve(next, extended, free, variables, deficits, depth + 1);
}

void verify(const Four &deleted) {
    ++cases;
    Bits base = donor;
    for (int x : deleted) base.reset(x);
    Rows count = donor_rows;
    // Partition the lost ordered pairs into deleted-kept, kept-deleted and
    // deleted-deleted, so no off-diagonal pair between two deletions is lost twice.
    for (int x : deleted) {
        for (int y : points) {
            int n = x + y;
            if (first <= n && n <= H) count[n] -= base[y] ? 2 : 1;
        }
    }
    Bits free = eligible(count, base);
    std::vector<int> variables, deficits;
    for (int x = 0; x < H; ++x)
        if (free[x]) variables.push_back(x);
    max_free = std::max(max_free, static_cast<int>(variables.size()));
    for (int n = first; n <= H; ++n)
        if (count[n] < lower[n]) deficits.push_back(n);
    if (solve(count, base, free, variables, deficits)) ++feasible;
}
} // namespace

int main() {
    int horizon, size;
    if (!(std::cin >> horizon >> size) || horizon != H || size < 1 || size > H) return 2;
    for (int i = 0; i < size; ++i) {
        int x;
        if (!(std::cin >> x) || x < 0 || x >= H || donor[x]) return 2;
        donor.set(x);
        points.push_back(x);
    }
    for (int x : points)
        for (int y : points)
            if (x + y <= H) ++donor_rows[x + y];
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
    const int size_pairs = static_cast<int>(pairs.size());
    for (int a = 0; a < size_pairs; ++a)
        for (int b = a + 1; b < size_pairs; ++b)
            for (int c = b + 1; c < size_pairs; ++c)
                for (int d = c + 1; d < size_pairs; ++d)
                    for (int mask = 0; mask < 16; ++mask)
                        verify({pairs[a][mask & 1], pairs[b][(mask >> 1) & 1],
                                pairs[c][(mask >> 2) & 1], pairs[d][mask >> 3]});
    std::cout << "seam pairs " << size_pairs << ", four-deletion choices " << cases
              << ", maximum singleton candidates " << max_free << ", rejected by maximal superset "
              << root_prunes << ", recursive states " << nodes << ", feasible choices " << feasible << '\n';
    return feasible == 0 && cases == 77520 ? 0 : 1;
}
