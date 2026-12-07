#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <queue>
#include <string>
#include <unordered_map>
#include <vector>

using U = std::uint64_t;
using Index = std::uint32_t;

struct Triple {
    std::array<U, 6> values;
    bool operator==(const Triple& other) const {
        return values == other.values;
    }
};
struct TripleHash {
    std::size_t operator()(const Triple& triple) const {
        std::size_t hash = 0x9e3779b97f4a7c15ULL;
        for (U value : triple.values) {
            hash ^= value + 0x9e3779b97f4a7c15ULL + (hash << 6) + (hash >> 2);
        }
        return hash;
    }
};
struct HeapItem {
    Index count;
    Index id;
};
struct HeapOrder {
    const std::vector<Triple>* triples;
    bool operator()(const HeapItem& a, const HeapItem& b) const {
        if (a.count != b.count) return a.count < b.count;
        const auto& x = (*triples)[a.id].values;
        const auto& y = (*triples)[b.id].values;
        U mx = std::max({x[0], x[2], x[4]});
        U my = std::max({y[0], y[2], y[4]});
        if (mx != my) return mx > my;
        return x > y;
    }
};

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    std::ifstream input(argv[1]);
    std::ofstream output(argv[2]);
    std::vector<Triple> triples;
    std::unordered_map<Triple, Index, TripleHash> lookup;
    std::vector<Index> row_keys;
    std::vector<Index> row_offsets{0};
    std::vector<Index> degrees;
    Index row_id;
    while (input >> row_id) {
        assert(row_id + 1 == row_offsets.size());
        std::array<U, 6> h, d;
        std::array<std::string, 6> squareclasses;
        for (int j = 0; j < 6; ++j) input >> h[j] >> d[j] >> squareclasses[j];
        assert(input);
        for (int i = 0; i < 4; ++i) {
            for (int j = i + 1; j < 5; ++j) {
                for (int k = j + 1; k < 6; ++k) {
                    if (squareclasses[i] == squareclasses[j] ||
                        squareclasses[i] == squareclasses[k] ||
                        squareclasses[j] == squareclasses[k]) continue;
                    Triple key{{h[i], d[i], h[j], d[j], h[k], d[k]}};
                    auto inserted = lookup.emplace(key, static_cast<Index>(triples.size()));
                    Index id = inserted.first->second;
                    if (inserted.second) {
                        triples.push_back(key);
                        degrees.push_back(0);
                    }
                    row_keys.push_back(id);
                    ++degrees[id];
                }
            }
        }
        assert(row_keys.size() > row_offsets.back());
        assert(row_keys.size() < (1ULL << 32));
        row_offsets.push_back(static_cast<Index>(row_keys.size()));
    }
    const Index rows = static_cast<Index>(row_offsets.size() - 1);
    lookup.clear();
    lookup.rehash(0);
    std::vector<Index> offsets(triples.size() + 1, 0);
    for (Index j = 0; j < triples.size(); ++j) offsets[j + 1] = offsets[j] + degrees[j];
    std::vector<Index> cursor = offsets;
    std::vector<Index> occurrences(row_keys.size());
    for (Index row = 0; row < rows; ++row) {
        for (Index at = row_offsets[row]; at < row_offsets[row + 1]; ++at) {
            Index id = row_keys[at];
            occurrences[cursor[id]++] = row;
        }
    }
    std::vector<HeapItem> heap_data;
    heap_data.reserve(triples.size());
    for (Index id = 0; id < triples.size(); ++id) heap_data.push_back({degrees[id], id});
    std::priority_queue<HeapItem, std::vector<HeapItem>, HeapOrder>
        heap(HeapOrder{&triples}, std::move(heap_data));
    std::vector<bool> active(rows, true);
    Index remaining = rows, selected = 0;
    output << "[";
    while (remaining) {
        assert(!heap.empty());
        HeapItem top = heap.top();
        heap.pop();
        if (top.count != degrees[top.id]) {
            heap.push({degrees[top.id], top.id});
            continue;
        }
        assert(top.count);
        std::vector<Index> covered;
        for (Index at = offsets[top.id]; at < offsets[top.id + 1]; ++at) {
            Index row = occurrences[at];
            if (!active[row]) continue;
            active[row] = false;
            covered.push_back(row);
            --remaining;
            for (Index j = row_offsets[row]; j < row_offsets[row + 1]; ++j) {
                assert(degrees[row_keys[j]]);
                --degrees[row_keys[j]];
            }
        }
        assert(covered.size() == top.count);
        if (selected) output << ",";
        const auto& key = triples[top.id].values;
        output << "[[";
        for (int j = 0; j < 3; ++j) {
            if (j) output << ",";
            output << "[" << key[2 * j] << "," << key[2 * j + 1] << "]";
        }
        output << "],[";
        for (std::size_t j = 0; j < covered.size(); ++j) {
            if (j) output << ",";
            output << covered[j];
        }
        output << "]]";
        ++selected;
    }
    output << "]\n";
    std::cerr << "rows=" << rows << " distinct_triples=" << triples.size()
              << " incidences=" << row_keys.size() << " selected=" << selected << "\n";
}
