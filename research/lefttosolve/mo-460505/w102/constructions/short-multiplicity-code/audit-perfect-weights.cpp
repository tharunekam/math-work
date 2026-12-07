// Exhaust the locally compatible line systems on a perfect eleven-cap at weight 49.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using U = std::uint64_t;
using Point = std::array<int, 5>;
int packingDefect = 2;

Point normalized(Point p) {
    for (int u : p) {
        if (!u) continue;
        for (int &v : p) v = u * v % 3;
        return p;
    }
    std::abort();
}

Point mix(Point x, const Point &y, int scale) {
    for (int j = 0; j < 5; ++j) x[j] = (x[j] + scale * y[j]) % 3;
    return normalized(x);
}

struct Candidate {
    U lo, hi, labels;
    int center;  // -1 for a passant
};

const std::array<Point, 11> cap{{
    {1,0,0,0,0}, {0,1,0,0,0}, {0,0,1,0,0}, {0,0,0,1,0}, {0,0,0,0,1},
    {1,1,1,1,0}, {1,2,1,0,1}, {0,1,2,1,1}, {1,0,2,2,1}, {1,2,2,1,2},
    {1,1,0,2,2}
}};
std::vector<std::pair<int,int>> edges;
std::vector<Candidate> candidates;
std::map<std::array<int,5>, U> results;

void construct() {
    std::map<Point,int> cells;
    for (int i = 0; i < 11; ++i)
        for (int j = i + 1; j < 11; ++j) {
            int e = edges.size();
            edges.emplace_back(i, j);
            for (int sign : {1,2}) {
                const bool fresh = cells.emplace(mix(cap[i], cap[j], sign), 2*e + sign - 1).second;
                if (!fresh) std::abort();
            }
        }
    std::map<Point,int> center;
    for (int i = 0; i < 11; ++i) center[cap[i]] = i;
    std::vector<Point> points;
    for (const auto &[p, code] : cells) points.push_back(p);
    points.insert(points.end(), cap.begin(), cap.end());
    assert(points.size() == 121);
    std::set<std::array<Point,4>> lines;
    for (int i = 0; i < 121; ++i)
        for (int j = i + 1; j < 121; ++j) {
            auto x = points[i], y = points[j];
            std::array<Point,4> line{x, y, mix(x,y,1), mix(x,y,2)};
            std::sort(line.begin(), line.end());
            lines.insert(line);
        }
    assert(lines.size() == 1210);
    for (const auto &line : lines) {
        Candidate t{0,0,0,-1};
        int short_count = 0;
        for (const auto &p : line) {
            if (center.count(p)) { ++short_count; t.center = center.at(p); continue; }
            int cell = cells.at(p);
            (cell < 64 ? t.lo : t.hi) |= U(1) << (cell % 64);
            t.labels |= U(1) << (cell / 2);
        }
        if (short_count <= 1) candidates.push_back(t);
    }
    assert(candidates.size() == 1155);
}

void record(int m, U omitted, const std::array<int,11> &tangencies, int passants) {
    std::array<int,11> degrees{};
    for (int e = 0; e < 55; ++e) if ((omitted >> e) & 1) {
        ++degrees[edges[e].first];
        ++degrees[edges[e].second];
    }
    int max_deficit = 0, min_weight_sum = 0;
    for (int i = 0; i < 11; ++i) {
        int deficit = degrees[i] - tangencies[i];
        max_deficit = std::max(max_deficit, deficit);
        min_weight_sum += (11 - deficit) / 3;
    }
    ++results[{m, passants, *std::max_element(degrees.begin(), degrees.end()),
               max_deficit, min_weight_sum}];
}

void add_missing(int left, int start, int m, U omitted,
                 const std::array<int,11> &tangencies, int passants) {
    if (!left) { record(m, omitted, tangencies, passants); return; }
    for (int i = start; i <= 55 - left; ++i)
        if (!(omitted & (U(1) << i)))
            add_missing(left-1, i+1, m, omitted | (U(1) << i), tangencies, passants);
}

void choose_lines(int m, int left, int first, U lo, U hi, U labels,
                  std::array<int,11> &tangencies, int passants) {
    if (!left) {
        add_missing(m - std::popcount(labels), 0, m, labels, tangencies, passants);
        return;
    }
    for (int j = first; j < int(candidates.size()); ++j) {
        const auto &t = candidates[j];
        if ((lo & t.lo) || (hi & t.hi)) continue;
        U merged = labels | t.labels;
        int n_passants = passants + (t.center == -1);
        if (std::popcount(merged) > m || n_passants > 3*packingDefect-m) continue;
        if (t.center >= 0) ++tangencies[t.center];
        choose_lines(m, left-1, j+1, lo|t.lo, hi|t.hi, merged, tangencies, n_passants);
        if (t.center >= 0) --tangencies[t.center];
    }
}

int main(int argc,char**argv) {
    if(argc!=3) { std::cerr << "expected section defect and largest m\n"; return 2; }
    packingDefect=std::stoi(argv[1]); int largest=std::stoi(argv[2]);
    if(packingDefect<0 || packingDefect>3 || largest<packingDefect || largest>3*packingDefect)return 2;
    construct();
    std::array<int,11> tangencies{};
    for (int m=packingDefect; m<=largest; ++m) {
        choose_lines(m, m-packingDefect, 0, 0, 0, 0, tangencies, 0);
        std::cerr << "completed " << m << "\n" << std::flush;
    }
    std::cout << "missing,passants,largest_omitted_degree,largest_net_deficit,"
                 "minimum_total_weight,packings\n";
    for (const auto &[key, count] : results) {
        for (int x : key) std::cout << x << ',';
        std::cout << count << '\n';
    }
}
