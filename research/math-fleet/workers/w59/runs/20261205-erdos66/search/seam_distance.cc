// Enumerate possible repairs to the first omitted row using exact integer counts.
// Input on stdin: exclusive horizon, cardinality, then the distinct set elements.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string_view>
#include <vector>

using Mask = unsigned __int128;
using std::vector;

static int weight(Mask value) {
    return std::popcount(static_cast<std::uint64_t>(value)) +
           std::popcount(static_cast<std::uint64_t>(value >> 64));
}

static int lower_bound_for_row(unsigned n) {
    const int k = std::bit_width(n + 1) - 1;
    int radius = 0;
    while (radius * radius < k) ++radius;
    return 2 * (k - radius);
}

struct Candidate { int point; Mask rows; int count; };
struct Stats {
    long long deletion_sets = 0, rejected_at_first_bound = 0, tested_pairs = 0;
    long long tested_triples = 0, surviving_triples = 0;
    long long lower_subsets = 0, full_checks = 0, feasible = 0;
    int max_rows = 0;
};

// Once all earlier lower bounds pass, test both sides, including every remaining
// optional donor deletion. Adding the horizon itself only makes the pair (0,H)
// possible, in two orders, and is free in a distance measured strictly below H.
static void finish(const vector<int> &points, const vector<int> &minimum, const vector<int> &maximum,
                   const vector<bool> &current, const vector<int> &counts, int deletions_left,
                   size_t first, vector<int> &removed, const vector<int> &added, Stats &stats) {
    const int horizon = static_cast<int>(counts.size()) - 1;
    int worst_upper = 0;
    for (int n = 64; n <= horizon; ++n) {
        if (n < horizon && counts[n] < minimum[n]) return;
        worst_upper = std::max(worst_upper, counts[n] - maximum[n]);
    }
    ++stats.full_checks;
    bool seam_ok = counts[horizon] >= minimum[horizon] ||
        (current[0] && counts[horizon] + 2 >= minimum[horizon] && counts[horizon] + 2 <= maximum[horizon]);
    if (worst_upper == 0 && seam_ok) {
        ++stats.feasible;
        if (stats.feasible <= 20) {
            std::cout << "repair: remove";
            for (int p : removed) std::cout << ' ' << p;
            std::cout << " add";
            for (int p : added) std::cout << ' ' << p;
            if (counts[horizon] < minimum[horizon]) std::cout << ' ' << horizon;
            std::cout << '\n';
        }
    }
    if (deletions_left == 0 || worst_upper > 2 * deletions_left) return;
    for (size_t j = first; j < points.size(); ++j) {
        int p = points[j];
        if (!current[p]) continue;
        auto smaller = current;
        auto reduced = counts;
        for (int q = 0; q < horizon && q+p <= horizon; ++q)
            if (current[q]) reduced[p+q] -= p == q ? 1 : 2;
        smaller[p] = false;
        removed.push_back(p);
        finish(points,minimum,maximum,smaller,reduced,deletions_left-1,j+1,removed,added,stats);
        removed.pop_back();
    }
}

// The new points are fixed. Every other removal must preserve each earlier
// floor individually. The set after all individually possible removals gives
// a lower bound on each row of every completion in this branch.
struct RemovalStats {
    long long triples = 0, root_impossible = 0;
    size_t max_removable = 0;
};

static void check_unlimited(const vector<int> &donor, const vector<int> &min_count,
                            const vector<int> &max_count, const vector<bool> &present,
                            const vector<int> &counts, const vector<int> &added, RemovalStats &stats) {
    ++stats.triples;
    const int H = static_cast<int>(counts.size()) - 1;
    vector<int> active = added;
    for (int p : donor) if (present[p]) active.push_back(p);
    vector<int> variables;
    for (int p : donor) if (present[p]) {
        bool allowed = true;
        for (int y : active) {
            int n = p + y;
            if (n < 64 || n >= H) continue;
            if (counts[n] - (p == y ? 1 : 2) < min_count[n]) { allowed = false; break; }
        }
        if (allowed) variables.push_back(p);
    }
    stats.max_removable = std::max(stats.max_removable,variables.size());
    auto least_set = present;
    auto least_rows = counts;
    for (int p : variables) {
        for (int q : active) {
            if (least_set[q] && p + q <= H) least_rows[p+q] -= (p == q ? 1 : 2);
        }
        least_set[p] = false;
    }
    // Every possible completion contains this least set. Adding H itself
    // can only increase counts. One excess row is enough to rule out all of them.
    for (int n = 64; n <= H; ++n) {
        if (least_rows[n] > max_count[n]) {
            ++stats.root_impossible;
            break;
        }
    }
}

int main(int argc, char **argv) {
    // This enumerator permits at most three additions. At radius eight,
    // a fourth addition is handled by the four-deletion verifier.
    int remaining_edit_budget = 3;
    RemovalStats removal_stats;
    bool allow_all_removals = argc == 2 && std::string_view(argv[1]) == "--three-addition-envelope";
    if (argc == 2 && std::string_view(argv[1]) == "--radius-eight") {
        remaining_edit_budget = 4;
    } else if (argc != 1 && !allow_all_removals) {
        std::cerr << "usage: seam_distance [--radius-eight|--three-addition-envelope]\n";
        return 1;
    }
    int horizon, size;
    if (!(std::cin >> horizon >> size) || horizon < 64 || size < 1) return 1;
    vector<int> points(size), rows(horizon + 1), min_count(horizon + 1), max_count(horizon + 1);
    vector<bool> present(horizon, false);
    for (int &p : points) {
        if (!(std::cin >> p) || p < 0 || p >= horizon || present[p]) return 1;
        present[p] = true;
    }
    for (int a : points) for (int b : points) if (a + b <= horizon) ++rows[a + b];
    for (int n = 64; n <= horizon; ++n) {
        min_count[n] = lower_bound_for_row(n);
        int upper = 4 * (std::bit_width(static_cast<unsigned>(n+1))-1) - min_count[n];
        max_count[n] = upper;
        if (n < horizon && (rows[n] < min_count[n] || rows[n] > upper)) return 2;
        if (n == horizon && rows[n] != upper + 8) return 2;
    }
    vector<std::array<int, 2>> pairs;
    for (int a : points) {
        if (2 * a == horizon) return 2; // This enumeration treats off-diagonal pairs only.
        if (a > 0 && 2*a < horizon && present[horizon-a]) pairs.push_back({a, horizon-a});
    }
    if (2 * static_cast<int>(pairs.size()) != rows[horizon]) return 2;
    vector<int> free;
    for (int i = 0; i < horizon; ++i) if (!present[i]) free.push_back(i);
    if (free.size() < 3) return 2;
    // Membership of a proposed insertion in a possible one-insertion representation.
    vector<vector<int>> covers(horizon);
    for (int n = 64; n < horizon; ++n) {
        for (int a : points) if (n >= a && !present[n-a]) covers[n].push_back(n-a);
        if (n % 2 == 0 && !present[n/2]) covers[n].push_back(n/2);
    }
    Stats stats;
    const int pair_count = pairs.size();
    for (int a = 0; a < pair_count; ++a) for (int b = a+1; b < pair_count; ++b)
    for (int c = b+1; c < pair_count; ++c) for (int d = c+1; d < pair_count; ++d) {
        const std::array<int,4> indices{a,b,c,d};
        for (unsigned choices = 0; choices < 16; ++choices) {
            ++stats.deletion_sets;
            std::array<int,4> deleted;
            for (int i = 0; i < 4; ++i) deleted[i] = pairs[indices[i]][(choices >> i) & 1];
            // Counts after the four forced deletions. Keep every deficit, including those
            // caused only by several deletions jointly. Further deletions cannot cure a deficit.
            auto residual = rows;
            for (int x : deleted) for (int p : points) if (x+p <= horizon) residual[x+p] -= 2;
            for (int x : deleted) for (int y : deleted) if (x+y <= horizon) ++residual[x+y];
            vector<int> deficits;
            for (int n = 64; n < horizon; ++n) if (residual[n] < min_count[n]) deficits.push_back(n);
            const int total = deficits.size();
            if (total > 128 || total == 0) throw std::runtime_error("unsupported deficit count");
            stats.max_rows = std::max(stats.max_rows, total);
            vector<Mask> unary(horizon), row_bit(2 * horizon);
            for (int i = 0; i < total; ++i) {
                const Mask bit = Mask(1) << i;
                int n = deficits[i];
                row_bit[n] = bit;
                for (int x : covers[n]) unary[x] |= bit;
            }
            const Mask all = total == 128 ? ~Mask(0) : (Mask(1) << total)-1;
            // Three distinct insertions add at most three further off-diagonal sum rows.
            // Even padding a smaller insertion set to size three keeps this necessary test valid.
            vector<Candidate> candidates;
            int best = 0;
            for (int x : free) {
                int count = weight(unary[x]);
                best = std::max(best, count);
                candidates.push_back({x,unary[x],count});
            }
            if (3*best + 3 < total) { ++stats.rejected_at_first_bound; continue; }
            std::sort(candidates.begin(), candidates.end(), [](const Candidate &x, const Candidate &y) {
                if (x.count != y.count) return x.count > y.count;
                return x.point < y.point;
            });
            std::set<vector<int>> tested_insertions;
            for (size_t i = 0; i < candidates.size(); ++i) {
                const auto &x = candidates[i];
                if (3*x.count + 3 < total) break;
                for (size_t j = i+1; j < candidates.size(); ++j) {
                    const auto &y = candidates[j];
                    // Order is descending by unary count. No later point has more hits than y.
                    if (2*y.count + x.count + 3 < total) break;
                    const Mask missing = all & ~(x.rows | y.rows | row_bit[x.point+y.point]);
                    const int outstanding = weight(missing);
                    if (outstanding > y.count + 2) continue;
                    ++stats.tested_pairs;
                    for (size_t k = j+1; k < candidates.size(); ++k) {
                        const auto &z = candidates[k];
                        if (z.count + 2 < outstanding) break;
                        ++stats.tested_triples;
                        if (missing & ~(z.rows | row_bit[x.point+z.point] | row_bit[y.point+z.point])) continue;
                        std::array<int,3> added{x.point,y.point,z.point};
                        // Permit donor points deleted above in `unary`, then recompute exactly here.
                        auto repaired = residual;
                        for (int v : added) {
                            for (int p : points) if (v+p < horizon) repaired[v+p] += 2;
                            for (int p : deleted) if (v+p < horizon) repaired[v+p] -= 2;
                            for (int w : added) if (v+w < horizon) ++repaired[v+w];
                        }
                        bool all_lower = true;
                        for (int n : deficits) if (repaired[n] < min_count[n]) { all_lower = false; break; }
                        if (all_lower) {
                            ++stats.surviving_triples;
                            // A repair with fewer than three insertions can be padded to a
                            // surviving triple. Test its subsets once per forced deletion set.
                            for (int subset = 0; subset < 8; ++subset) {
                                vector<int> kept;
                                for (int t = 0; t < 3; ++t) if (subset & (1 << t)) kept.push_back(added[t]);
                                std::sort(kept.begin(), kept.end());
                                if (!tested_insertions.insert(kept).second) continue;
                                auto counts = residual;
                                auto current = present;
                                for (int p : deleted) current[p] = false;
                                for (int v : kept) {
                                    for (int p : points) if (v+p <= horizon && current[p]) counts[v+p] += 2;
                                    for (int w : kept) if (v+w <= horizon) ++counts[v+w];
                                    current[v] = true;
                                }
                                if (std::any_of(deficits.begin(), deficits.end(),
                                    [&](int n) {return counts[n] < min_count[n];})) continue;
                                ++stats.lower_subsets;
                                if (allow_all_removals) {
                                    check_unlimited(points,min_count,max_count,current,counts,kept,removal_stats);
                                    continue;
                                }
                                vector<int> removed(deleted.begin(), deleted.end());
                                finish(points,min_count,max_count,current,counts,remaining_edit_budget-static_cast<int>(kept.size()),
                                       0,removed,kept,stats);
                            }
                        }
                    }
                }
            }
        }
    }
    if (allow_all_removals) {
        std::cout << "forced seam deletion choices " << stats.deletion_sets
                  << ", earlier-floor survivors " << removal_stats.triples
                  << ", maximum individually removable " << removal_stats.max_removable
                  << ", excluded by a ceiling at the least set " << removal_stats.root_impossible << '\n';
        return removal_stats.root_impossible == removal_stats.triples ? 0 : 3;
    }
    std::cout << "deletion_sets " << stats.deletion_sets << " max_deficits " << stats.max_rows
              << " rejected_at_first_bound " << stats.rejected_at_first_bound << " pairs_tested " << stats.tested_pairs
              << " triples_tested " << stats.tested_triples << " lower_survivors " << stats.surviving_triples
              << " lower_subsets " << stats.lower_subsets << " full_checks " << stats.full_checks
              << " feasible " << stats.feasible << '\n';
}
