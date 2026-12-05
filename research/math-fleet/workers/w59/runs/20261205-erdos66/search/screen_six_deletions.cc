// Enumerate necessary candidates for exactly six deletions from the H4382 donor.
// stdout contains six sorted coordinates per surviving presentation.
// stderr reports counts. Each test is necessary; a separate exact solver checks survivors.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Mask = std::uint64_t;
using std::vector;
using Core = std::array<int, 4>; // Donor indices, one per distinct seam pair.
constexpr int first_row = 64;

struct Candidate {
    Mask clauses = 0;
    int max_hits = 0;
    vector<Mask> by_donor;
    vector<vector<Mask>> at_clause;
    std::array<Mask, 256> cache_keys{};
    std::array<bool, 256> cache_values{};

    Mask uncovered(const Core &core) const {
        Mask remaining = clauses;
        for (int i : core) remaining &= ~by_donor[i];
        return remaining;
    }

    void prepare() {
        vector<Mask> patterns = by_donor;
        std::sort(patterns.begin(), patterns.end(), [](Mask a, Mask b) {
            if (std::popcount(a) != std::popcount(b)) return std::popcount(a) > std::popcount(b);
            return a < b;
        });
        patterns.erase(std::unique(patterns.begin(), patterns.end()), patterns.end());
        vector<Mask> maximal;
        for (Mask pattern : patterns) {
            const bool dominated = std::any_of(maximal.begin(), maximal.end(),
                [pattern](Mask other) { return (pattern & ~other) == 0; });
            if (!pattern || dominated) continue;
            maximal.push_back(pattern);
            max_hits = std::max(max_hits, std::popcount(pattern));
            for (Mask bits = pattern; bits; bits &= bits - 1)
                at_clause[std::countr_zero(bits)].push_back(pattern);
        }
    }

    bool cover_with_two(Mask missing) {
        if (!missing) return true;
        if (std::popcount(missing) > 2 * max_hits) return false;
        const unsigned slot = static_cast<unsigned>((missing * 11400714819323198485ull) >> 56);
        if (cache_keys[slot] == missing) return cache_values[slot];
        bool found = false;
        for (Mask first : at_clause[std::countr_zero(missing)]) {
            const Mask rest = missing & ~first;
            if (!rest) { found = true; break; }
            if (std::popcount(rest) > max_hits) continue;
            const auto &choices = at_clause[std::countr_zero(rest)];
            found = std::any_of(choices.begin(), choices.end(),
                [rest](Mask second) { return (rest & ~second) == 0; });
            if (found) break;
        }
        cache_keys[slot] = missing;
        cache_values[slot] = found;
        return found;
    }
};

struct Donor {
    int horizon = 0;
    vector<int> points, index, rows, lower, upper;
    vector<std::array<int, 2>> seam;
    vector<Candidate> candidates;

    void read() {
        int size = 0;
        if (!(std::cin >> horizon >> size) || horizon < first_row || size < 1 || size > horizon)
            throw std::runtime_error("invalid horizon or donor size");
        index.assign(horizon, -1);
        points.resize(size);
        for (int i = 0; i < size; ++i) {
            int &x = points[i];
            if (!(std::cin >> x) || x < 0 || x >= horizon || index[x] >= 0)
                throw std::runtime_error("invalid donor coordinate");
            index[x] = i;
        }
        rows.resize(horizon + 1);
        lower.resize(horizon + 1);
        upper.resize(horizon + 1);
        for (int x : points) for (int y : points)
            if (x + y <= horizon) ++rows[x+y];
        for (int n = first_row; n <= horizon; ++n) {
            const int level = std::bit_width(static_cast<unsigned>(n+1)) - 1;
            int radius = 0;
            while (radius * radius < level) ++radius;
            lower[n] = 2 * (level - radius);
            upper[n] = 2 * (level + radius);
            if (n < horizon && (rows[n] < lower[n] || rows[n] > upper[n]))
                throw std::runtime_error("donor fails an earlier row");
        }
        for (int x : points)
            if (x > 0 && 2*x < horizon && index[horizon-x] >= 0)
                seam.push_back({index[x], index[horizon-x]});
        if (rows[horizon] != upper[horizon] + 8 || rows[horizon] != 2 * int(seam.size()))
            throw std::runtime_error("expected eight excess representations, all off diagonal");
    }

    void build_clauses() {
        candidates.resize(horizon);
        for (int x = 0; x < horizon; ++x) {
            if (index[x] >= 0) continue;
            Candidate &c = candidates[x];
            c.by_donor.resize(points.size());
            for (int n = first_row; n < horizon; ++n) {
                const int y = n - x;
                const int gain = 2 * (y >= 0 && index[y] >= 0) + (x == y);
                if (rows[n] + gain <= upper[n]) continue;
                if (c.at_clause.size() >= 63) throw std::runtime_error("clause mask capacity exceeded");
                const Mask clause = Mask(1) << c.at_clause.size();
                c.clauses |= clause;
                c.at_clause.emplace_back();
                for (int i = 0; i < int(points.size()); ++i) {
                    const int partner = n - points[i];
                    if (partner == x || (partner >= 0 && index[partner] >= 0)) c.by_donor[i] |= clause;
                }
            }
            c.prepare();
        }
    }
};

struct Pair { int a, b; };
struct Floor { int row; vector<Pair> options; };
struct Stats {
    std::uint64_t cores = 0, possible_cores = 0, rare_options = 0, tested = 0, printed = 0;
};

void screen(Donor &d, const Core &core, Stats &stats) {
    ++stats.cores;
    const int H = d.horizon, K = static_cast<int>(d.points.size());
    vector<int> residual = d.rows;
    vector<char> present(H);
    for (int x : d.points) present[x] = true;
    for (int id : core) {
        const int x = d.points[id];
        for (int y : d.points)
            if (present[y] && x+y <= H) residual[x+y] -= (x == y ? 1 : 2);
        present[x] = false;
    }
    vector<signed char> possible_cache(H, -1);
    auto possible = [&](int x) {
        if (d.index[x] >= 0) return bool(present[x]);
        if (possible_cache[x] < 0) {
            Candidate &c = d.candidates[x];
            possible_cache[x] = c.cover_with_two(c.uncovered(core));
        }
        return bool(possible_cache[x]);
    };
    auto for_options = [&](int row, auto accept) {
        for (int x = 0; 2*x <= row; ++x) {
            const int y = row-x;
            if (!(present[x] && present[y]) && possible(x) && possible(y))
                if (!accept(Pair{x,y})) break;
        }
    };

    // Reject a core as soon as even the union of individually possible points misses a floor.
    int rarest = H;
    vector<int> deficits;
    for (int n = first_row; n < H; ++n) {
        if (residual[n] >= d.lower[n]) continue;
        deficits.push_back(n);
        int options = 0, gain = 0;
        for_options(n, [&](Pair o) {
            ++options;
            gain += o.a == o.b ? 1 : 2;
            return options < rarest || residual[n] + gain < d.lower[n];
        });
        if (residual[n] + gain < d.lower[n]) return;
        rarest = std::min(rarest, options);
    }
    ++stats.possible_cores;
    if (!deficits.empty()) stats.rare_options += rarest;

    vector<vector<Pair>> option_cache(H);
    vector<char> ready(H);
    auto options_for = [&](int row) -> const vector<Pair>& {
        if (!ready[row]) {
            for_options(row, [&](Pair o) { option_cache[row].push_back(o); return true; });
            ready[row] = true;
        }
        return option_cache[row];
    };
    for (int n : deficits) options_for(n);
    std::sort(deficits.begin(), deficits.end(), [&](int a, int b) {
        return option_cache[a].size() < option_cache[b].size();
    });

    vector<Mask> remaining(H);
    for (int x = 0; x < H; ++x)
        if (d.index[x] < 0) remaining[x] = d.candidates[x].uncovered(core);
    auto allowed = [&](int x, int p, int q) {
        if (d.index[x] >= 0) return present[x] && d.index[x] != p && d.index[x] != q;
        const auto &hits = d.candidates[x].by_donor;
        return (remaining[x] & ~(hits[p] | hits[q])) == 0;
    };
    // Two deletions can lower a row by at most four. Only rows with less slack can newly fail.
    vector<vector<int>> endangered(K);
    for (int t = 0; t < K; ++t) {
        if (!present[d.points[t]]) continue;
        for (int v : d.points) {
            int n = d.points[t] + v;
            if (present[v] && n >= first_row && n < H && residual[n] < d.lower[n]+4)
                endangered[t].push_back(n);
        }
        std::sort(endangered[t].begin(), endangered[t].end(), [&](int a, int b) {
            return residual[a]-d.lower[a] < residual[b]-d.lower[b];
        });
    }
    auto can_reach_floor = [&](int n, int p, int q) {
        const int a = d.points[p], b = d.points[q];
        int count = residual[n];
        if (a <= n && present[n-a]) count -= (a == n-a ? 1 : 2);
        if (b <= n && present[n-b] && n-b != a) count -= (b == n-b ? 1 : 2);
        if (count >= d.lower[n]) return true;
        for (const Pair &o : options_for(n)) {
            if (allowed(o.a,p,q) && allowed(o.b,p,q)) count += (o.a == o.b ? 1 : 2);
            if (count >= d.lower[n]) return true;
        }
        return false;
    };
    vector<char> seen(K*K);
    auto check_pair = [&](int p, int q) {
        if (p == q || !present[d.points[p]] || !present[d.points[q]]) return;
        if (q < p) std::swap(p,q);
        if (seen[p*K+q]) return;
        seen[p*K+q] = true;
        ++stats.tested;
        for (int n : deficits) if (!can_reach_floor(n,p,q)) return;
        for (int t : {p,q})
            for (int n : endangered[t]) if (!can_reach_floor(n,p,q)) return;
        std::array<int,6> removed{d.points[core[0]],d.points[core[1]],d.points[core[2]],
            d.points[core[3]],d.points[p],d.points[q]};
        std::sort(removed.begin(), removed.end());
        ++stats.printed;
        for (int x : removed) std::cout << x << ' ';
        std::cout << '\n';
    };
    if (deficits.empty()) {
        for (int p = 0; p < K; ++p) for (int q = p+1; q < K; ++q) check_pair(p,q);
        return;
    }
    // Every repair must realize a new pair on the chosen row. A still-unhit clause
    // of either operand must be hit by p or q; let p denote one such endpoint.
    for (const Pair &o : options_for(deficits.front())) {
        const int x = remaining[o.a] ? o.a : o.b;
        const Mask needed = remaining[x];
        for (int p = 0; p < K; ++p) {
            if (!present[d.points[p]]) continue;
            if (needed && !(d.candidates[x].by_donor[p] & (needed & -needed))) continue;
            for (int q = 0; q < K; ++q)
                if (q != p && present[d.points[q]] && allowed(o.a,p,q) && allowed(o.b,p,q))
                    check_pair(p,q);
        }
    }
}

int main(int argc, char **argv) {
    const int begin = argc > 1 ? std::stoi(argv[1]) : 0;
    const int end = argc > 2 ? std::stoi(argv[2]) : std::numeric_limits<int>::max();
    if (argc > 3 || begin < 0 || end < begin) return 2;
    Donor d;
    d.read();
    d.build_clauses();
    Stats stats;
    int core = 0;
    const int count = static_cast<int>(d.seam.size());
    for (int i = 0; i < count; ++i) for (int j = i+1; j < count; ++j)
    for (int k = j+1; k < count; ++k) for (int l = k+1; l < count; ++l)
    for (int pattern = 0; pattern < 16; ++pattern) {
        if (begin <= core && core < end) {
            const Core ids{d.seam[i][pattern&1], d.seam[j][(pattern>>1)&1],
                d.seam[k][(pattern>>2)&1], d.seam[l][pattern>>3]};
            screen(d,ids,stats);
        }
        ++core;
    }
    std::cerr << "cores " << stats.cores << ", nonempty maximal superset on critical floors "
              << stats.possible_cores << ", options on rarest floor " << stats.rare_options
              << ", extra deletion pairs tested " << stats.tested
              << ", surviving six-deletion presentations " << stats.printed << '\n';
    return std::cout && std::cerr ? 0 : 1;
}
