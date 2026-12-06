#include <algorithm>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Row = std::pair<int, int>; // divisor minus row cap, first anchor
constexpr int period = 223092870; // product of all primes up to 23
constexpr int baseline = 100;

static void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

static int residue(int x, int q) {
    return (x % q + q) % q;
}

static bool prime(int x) {
    for (int q = 2; q * q <= x; ++q) if (x % q == 0) return false;
    return x >= 2;
}

static int penalty(const std::vector<Row>& rows) {
    std::set<int> divisors, levels[3];
    int left = -10000, right = 10000;
    for (auto [h, x] : rows) {
        int d = baseline + h;
        require(0 < d && d <= baseline, "divisor outside baseline");
        require(divisors.insert(d).second, "repeated divisor");
        left = std::max(left, x - d);
        right = std::min(right, x + 3 * d);
        for (int j = 0; j < 3; ++j) levels[j].insert(x + j * d);
    }
    require(*divisors.rbegin() == baseline, "unnormalized cap");
    require(left < *levels[0].begin() && *levels[0].rbegin() < *levels[1].begin() &&
            *levels[1].rbegin() < *levels[2].begin() && *levels[2].rbegin() < right,
            "border or separation check failed");
    require(levels[0].size() + levels[1].size() + levels[2].size() < rows.size(),
            "no Hall obstruction");
    return 4 * baseline - (right - left + 1);
}

// Allowed residues of the translated cap modulo each prime power.
// Differences of distinct moduli are fixed, so no larger power is relevant.
static std::vector<std::vector<int>> restrictions(const std::vector<Row>& rows) {
    int span = 0;
    for (auto [h, x] : rows) span = std::max(span, -h);
    std::vector<std::vector<int>> result;
    for (int p = 2; p <= span; ++p) {
        if (!prime(p)) continue;
        int pk = p;
        while (pk * p <= span) pk *= p;
        std::vector<int> allowed(pk, 1);
        for (auto [a, x] : rows) for (auto [b, y] : rows) {
            for (int q = p; q <= pk; q *= p) {
                if ((a - b) % q || (x - y) % q == 0) continue;
                for (int i = residue(-a, q); i < pk; i += q) allowed[i] = 0;
            }
        }
        int step = 1;
        while (step < pk) {
            bool repeats = true;
            for (int i = 0; i < pk; ++i) if (allowed[i] != allowed[i % step]) repeats = false;
            if (repeats) break;
            step *= p;
        }
        if (step == 1 && allowed[0]) continue;
        require(period % step == 0, "template exceeds common period");
        allowed.resize(step);
        result.push_back(allowed);
    }
    return result;
}

static void mark(const std::vector<std::vector<int>>& sieve, int i, int r, int stride,
                 uint8_t value, std::vector<uint8_t>& best, int lo, int hi) {
    if (r >= hi || r + ((hi - 1 - r) / stride) * stride < lo) return;
    if (i == static_cast<int>(sieve.size())) {
        int first = r < lo ? r + (lo - r + stride - 1) / stride * stride : r;
        for (int t = first; t < hi; t += stride) best[t-lo] = std::min(best[t-lo], value);
        return;
    }
    int q = static_cast<int>(sieve[i].size());
    for (int j = 0, t = r; j < q; ++j, t += stride) {
        if (sieve[i][t % q]) mark(sieve, i + 1, t, stride * q, value, best, lo, hi);
    }
}

int main(int argc, char** argv) {
    require(argc == 2, "pass the template data path");
    std::ifstream source(argv[1]);
    require(source.good(), "cannot read template data");
    std::vector<std::pair<int, std::vector<std::vector<int>>>> templates_data;
    int count, templates = 0;
    while (source >> count) {
        require(1 <= count && count <= 100, "invalid row count");
        std::vector<Row> rows(count);
        for (auto& [h, x] : rows) require(bool(source >> h >> x), "truncated template");
        int c = penalty(rows);
        require(c >= 0 && c < 255, "penalty out of byte range");
        auto sieve = restrictions(rows);
        templates_data.emplace_back(c, std::move(sieve));
        ++templates;
    }
    require(templates > 0, "empty input");
    // F(99) >= 285 follows from the independent 96-row-cap witness.
    int triangular = 4 * (baseline - 1) - 285;
    int first = -1, last = -1, maxgap = 0, accepted = 0;
    int maxpenalty[2] = {0, 0}, argmax[2] = {0, 0}, end[2];
    for (int cycle = 0; cycle < 2; ++cycle) {
        for (int lo = 0; lo < period; lo += 4000000) {
          int hi = std::min(period, lo + 4000000);
          std::vector<uint8_t> best(hi-lo, 255);
          for (const auto& [pen, sieve] : templates_data)
              mark(sieve, 0, 0, 1, static_cast<uint8_t>(pen), best, lo, hi);
          for (int t = lo; t < hi; ++t) {
            int n = t + cycle*period;
            if (n < baseline) continue;
            int c = best[t-lo];
            triangular += 4;
            if (c < 255) {
                triangular = std::min(triangular, c);
                if (cycle == 1) {
                    if (first < 0) first = t;
                    if (last >= 0) maxgap = std::max(maxgap, t - last);
                    last = t;
                    ++accepted;
                }
            }
            if (triangular > maxpenalty[cycle]) {
                maxpenalty[cycle] = triangular;
                argmax[cycle] = n;
            }
        }
        }
        end[cycle] = triangular;
    }
    require(end[0] == end[1], "cycle-end recurrence did not stabilize");
    maxgap = std::max(maxgap, period + first - last);
    std::cout << "templates " << templates << " period " << period << " accepted " << accepted
              << " first-index " << first << " last-index " << last
              << " wrap-gap " << period+first-last << " max-gap " << maxgap
              << " first-cycle " << maxpenalty[0] << " at " << argmax[0]
              << " periodic-cycle " << maxpenalty[1] << " at " << argmax[1]
              << " equal-end " << end[0] << '\n';
}
