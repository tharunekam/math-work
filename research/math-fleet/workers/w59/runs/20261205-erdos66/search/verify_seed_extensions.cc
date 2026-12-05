// Test all one-point donor-deletion extensions of a finite seed table.
// Build: c++ -O3 -std=c++20 verify_seed_extensions.cc -o verify_seed_extensions
// Run: ./verify_seed_extensions seeds.tsv survivors.tsv witnesses.tsv [--list] < 4382.in
#include <algorithm>
#include <array>
#include <bit>
#include <bitset>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <sstream>
#include <vector>

namespace {
constexpr int H = 4382;
constexpr int first = 64;
using Bits = std::bitset<H + 1>;
using Rows = std::array<int, H + 1>;
using Deletions = std::vector<int>;

Rows lower{}, upper{}, donor_rows{};
Bits donor;
std::vector<int> points;
std::uint64_t cases = 0, root_prunes = 0, nodes = 0, feasible = 0;
int max_free = 0;
Bits witness;
std::ofstream survivors, witnesses;
bool list_only = false;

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

    if (branch < 0) { witness = base; return true; }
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

void verify(const Deletions &deleted) {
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
    for (int n : deficits) {
        if (maximum_row(n, count[n], base, free, variables) < lower[n]) {
            ++root_prunes;
            return;
        }
    }
    for (int x : deleted) survivors << x << '\t';
    survivors << variables.size() << '\n';
    if (list_only) return;
    if (solve(count, base, free, variables, deficits)) {
        // Independently evaluate every ordered representation of the witness.
        if ((donor & ~witness).count() != deleted.size()) throw std::runtime_error("wrong deletion count");
        Rows verified{};
        std::vector<int> selected;
        for (int x = 0; x < H; ++x)
            if (witness[x]) selected.push_back(x);
        for (int a : selected)
            for (int b : selected)
                if (a+b <= H) ++verified[a+b];
        for (int n = first; n <= H; ++n)
            if (verified[n] < lower[n] || verified[n] > upper[n])
                throw std::runtime_error("invalid positive repair");
        ++feasible;
        for (int x : deleted) witnesses << x << '\t';
        bool comma = false;
        for (int x : selected) {
            if (donor[x]) continue;
            if (comma) witnesses << ',';
            witnesses << x;
            comma = true;
        }
        witnesses << '\n' << std::flush;
    }
}
} // namespace

int main(int argc, char **argv) {
    if (argc != 4 && argc != 5) return 2;
    const bool patterns = argc == 5 && std::string(argv[4]) == "--patterns";
    if (argc == 5 && !patterns) {
        if (std::string(argv[4]) != "--list") return 2;
        list_only = true;
    }
    std::ifstream seeds(argv[1]);
    survivors.open(argv[2]);
    witnesses.open(argv[3]);
    if (!seeds || !survivors || !witnesses) return 2;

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
    std::string line, column;
    if (patterns) {
        std::set<Deletions> unique;
        std::uint64_t total = 0;
        while (std::getline(seeds,line)) {
            std::istringstream input(line);
            Deletions d(6);
            for (int &x : d)
                if (!(input >> x) || x<0 || x>=H || !donor[x]) return 2;
            if (input >> column || !std::is_sorted(d.begin(),d.end()) ||
                std::adjacent_find(d.begin(),d.end())!=d.end()) return 2;
            ++total;
            if (unique.insert(d).second) verify(d);
        }
        survivors.close();
        witnesses.close();
        if (!seeds.eof() || !survivors || !witnesses) return 2;
        std::cout << "six-deletion presentations " << total << ", distinct sets " << cases
                  << ", rejected by maximal superset " << root_prunes << ", maximal survivors "
                  << cases-root_prunes << ", maximum eligible insertions " << max_free
                  << ", Boolean search states " << nodes << ", feasible " << feasible << '\n';
        return 0;
    }
    if (!std::getline(seeds, line)) return 2;
    std::istringstream header(line);
    int seed_size = 0;
    while (header >> column && column != "eligible_insertions") {
        if (column != "d" + std::to_string(seed_size+1)) return 2;
        ++seed_size;
    }
    if (column != "eligible_insertions" || seed_size < 4 || seed_size >= size || header >> column) return 2;
    for (int i=1; i<=seed_size+1; ++i) {
        survivors << 'd' << i << '\t';
        witnesses << 'd' << i << '\t';
    }
    survivors << "eligible_insertions\n";
    witnesses << "insertions\n";
    std::set<Deletions> input_seeds, all_sets;
    std::uint64_t presentations = 0;
    while (std::getline(seeds, line)) {
        std::istringstream entry(line);
        Deletions seed(seed_size);
        for (int &d : seed)
            if (!(entry >> d) || d < 0 || d >= H || !donor[d]) return 2;
        int eligible_count;
        if (!(entry >> eligible_count) || eligible_count <= 0 || !std::is_sorted(seed.begin(), seed.end())
            || std::adjacent_find(seed.begin(),seed.end()) != seed.end() || !input_seeds.insert(seed).second) return 2;
        for (int t : points) {
            if (std::binary_search(seed.begin(), seed.end(), t)) continue;
            auto extended = seed;
            extended.insert(std::lower_bound(extended.begin(), extended.end(), t), t);
            all_sets.insert(std::move(extended));
            ++presentations;
        }
    }
    if (input_seeds.empty() || presentations != input_seeds.size()*(size-seed_size)) return 2;
    for (const auto &deletion : all_sets) verify(deletion);
    survivors.close();
    witnesses.close();
    if (!survivors || !witnesses) return 2;
    std::cout << "seed size " << seed_size << ", seeds " << input_seeds.size()
              << ", one-more-deletion presentations " << presentations << ", distinct sets " << cases << ", maximum singleton candidates " << max_free
              << ", rejected by maximal superset " << root_prunes
              << ", maximal survivors " << (cases-root_prunes) << ", Boolean search states " << nodes;
    if (list_only) std::cout << ", list only\n";
    else std::cout << ", feasible " << feasible << '\n';
}
