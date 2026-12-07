// Export the chronological equalities introduced by one signed line orbit.
// The companion Python checker independently replays each geometric join,
// verifies the fixed point, and applies the pinned translated-plane test.
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace {
constexpr int points = 2187;
constexpr int fragments = 3481;
constexpr int cells = fragments * points;
using Edge = std::array<std::uint16_t, 6>;
int low_sum[81][81];
int negative[points];

int add(int x, int y) {
    return low_sum[x % 81][y % 81] + 81 * low_sum[x / 81][y / 81];
}

int subtract(int x, int y) { return add(x, negative[y]); }
int representative(int x) { return std::min(x, negative[x]); }

void initialize_arithmetic() {
    for (int x = 0; x < 81; ++x)
        for (int y = 0; y < 81; ++y)
            for (int p = 1; p < 81; p *= 3)
                low_sum[x][y] += ((x / p + y / p) % 3) * p;
    for (int x = 0; x < points; ++x)
        negative[x] = add(x, x);
}

template<class T>
std::vector<T> read_table(const std::string& path, std::size_t count) {
    std::vector<T> table(count);
    std::ifstream in(path, std::ios::binary);
    if (!in.read(reinterpret_cast<char*>(table.data()), count * sizeof(T)) || in.peek() != EOF)
        throw std::runtime_error("incorrect size or missing file: " + path);
    return table;
}

struct Baseline {
    const std::vector<std::uint32_t> label = read_table<std::uint32_t>("export.groups", cells);
    std::vector<std::uint8_t> truth = std::vector<std::uint8_t>(cells);
    std::vector<int> interior, directions;
    std::array<int, points> signed_sum;

    Baseline() {
        signed_sum.fill(-1);
        std::ifstream in("native-initial.txt");
        int d, t;
        while (in >> d >> t) {
            if (d < 0 || d >= points || t < 0 || t >= points || signed_sum[d] != -1)
                throw std::runtime_error("invalid original signed value");
            signed_sum[d] = t;
            directions.push_back(d);
        }
        if (directions.size() != 109)
            throw std::runtime_error("expected 109 marked directions");
        auto flags = read_table<std::uint8_t>("physical-6118.bin", cells);
        for (int c = 0; c < cells; ++c) {
            if (label[c] >= cells || flags[c] > 2)
                throw std::runtime_error("invalid physical label or incidence");
            truth[label[c]] |= flags[c];
            if (flags[c] == 1) interior.push_back(c);
        }
    }
};

struct ConditionalForest {
    const Baseline& base;
    const int total;
    std::array<int, points> sums;
    std::vector<int> arms;
    std::unordered_map<int,int> parent, rank, truth;
    std::vector<Edge> edges;
    std::vector<std::uint32_t> additional;

    ConditionalForest(const Baseline& input, int t) : base(input), total(t), sums(input.signed_sum) {
        if (t < 0 || t >= points) throw std::runtime_error("signed total outside F3^7");
        std::set<int> candidates{41, representative(add(41,t)), representative(subtract(41,t))};
        for (int d : candidates) {
            if (sums[d] >= 0 && sums[d] != t) throw std::runtime_error("inconsistent signed root");
            sums[d] = t;
            arms.push_back(d);
        }
    }

    int root(int k) {
        int r = k;
        while (parent.count(r)) r = parent.at(r);
        while (k != r) {
            int old = parent.at(k);
            parent[k] = r;
            k = old;
        }
        return r;
    }

    int state(int k) {
        int r = root(k);
        auto found = truth.find(r);
        return found == truth.end() ? base.truth[r] : found->second;
    }

    void add_lines(int cell, const std::vector<int>& directions) {
        int f = cell / points, x = cell % points;
        for (int d : directions) {
            int s = sums[d];
            for (int off : {d, negative[d]}) {
                int y = add(x, off), z = subtract(s, add(x, y));
                if (y >= z) continue;
                int a = root(base.label[f*points+y]), b = root(base.label[f*points+z]);
                if (a == b) continue;
                int merged = state(a) | state(b);
                if (merged == 3) throw std::runtime_error("conditional interior/exterior collision");
                edges.push_back({static_cast<std::uint16_t>(f), static_cast<std::uint16_t>(x),
                                 static_cast<std::uint16_t>(y), static_cast<std::uint16_t>(z),
                                 static_cast<std::uint16_t>(d), static_cast<std::uint16_t>(s)});
                if (rank[a] < rank[b]) std::swap(a,b);
                if (rank[a] == rank[b]) ++rank[a];
                parent[b] = a;
                truth[a] = merged;
            }
        }
    }

    void saturate() {
        for (int cell : base.interior) add_lines(cell, arms);
        std::unordered_set<int> visited;
        while (true) {
            std::unordered_set<int> new_labels;
            for (const auto& entry : rank) {
                int k = entry.first;
                if (!base.truth[k] && !visited.count(k) && state(k) == 1)
                    new_labels.insert(k);
            }
            if (new_labels.empty()) return;
            std::size_t first = additional.size();
            for (int c = 0; c < cells; ++c)
                if (new_labels.count(base.label[c])) additional.push_back(c);
            visited.insert(new_labels.begin(), new_labels.end());
            for (std::size_t i = first; i < additional.size(); ++i) {
                add_lines(additional[i], arms);
                add_lines(additional[i], base.directions);
            }
        }
    }

    void save() const {
        std::string suffix = std::to_string(total) + ".bin";
        std::ofstream forest("trace-" + suffix, std::ios::binary);
        std::ofstream added("points-" + suffix, std::ios::binary);
        static_assert(sizeof(Edge) == 12);
        forest.write(reinterpret_cast<const char*>(edges.data()), edges.size() * sizeof(Edge));
        added.write(reinterpret_cast<const char*>(additional.data()), additional.size() * sizeof(std::uint32_t));
        if (!forest || !added) throw std::runtime_error("cannot write output");
    }
};
}

int main(int argc, char** argv) {
    if (argc < 2) throw std::runtime_error("supply at least one signed total for direction 41");
    std::uint32_t byte_order = 1;
    if (*reinterpret_cast<const std::uint8_t*>(&byte_order) != 1)
        throw std::runtime_error("frozen table format is little endian");
    initialize_arithmetic();
    Baseline base;
    for (int i = 1; i < argc; ++i) {
        ConditionalForest forest(base, std::stoi(argv[i]));
        forest.saturate();
        forest.save();
        std::cout << forest.total << " conditional points " << forest.additional.size()
                  << " line equalities " << forest.edges.size() << std::endl;
    }
}
