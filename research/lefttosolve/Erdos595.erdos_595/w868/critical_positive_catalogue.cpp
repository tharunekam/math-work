// Enumerate K4-free graphs requiring at least five colours through order 12.
// Compile with c++ -std=c++20 -O3 critical_positive_catalogue.cpp -o catalogue.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <vector>

constexpr int capacity = 12;
using Mask = unsigned;
using Graph = std::array<Mask, capacity>;
using Keys = std::array<std::uint64_t, capacity>;

Mask all(int n) { return (1u << n) - 1; }
int first(Mask set) { return std::countr_zero(set); }
Mask removeFirst(Mask set) { return set & (set - 1); }

void addEdge(Graph &graph, int u, int v) {
    graph[u] |= 1u << v;
    graph[v] |= 1u << u;
}

bool independent(const Graph &graph, Mask set) {
    for (Mask rest = set; rest; rest = removeFirst(rest)) {
        if (graph[first(rest)] & set) return false;
    }
    return true;
}

bool triangleFree(const Graph &graph, Mask set) {
    for (Mask rest = set; rest; rest = removeFirst(rest)) {
        if (!independent(graph, graph[first(rest)] & set)) return false;
    }
    return true;
}

bool fourFree(const Graph &graph) {
    for (Mask neighbours : graph) {
        if (!triangleFree(graph, neighbours)) return false;
    }
    return true;
}

bool saturated(const Graph &graph, int n) {
    for (int v = 0; v < n; ++v) {
        for (int u = 0; u < v; ++u) {
            if ((graph[v] & (1u << u)) == 0 && independent(graph, graph[u] & graph[v])) return false;
        }
    }
    return true;
}

bool extendColouring(const Graph &graph, Mask left, const Graph &choices) {
    if (left == 0) return true;
    int vertex = first(left);
    for (Mask rest = left; rest; rest = removeFirst(rest)) {
        int v = first(rest);
        if (std::popcount(choices[v]) < std::popcount(choices[vertex])) vertex = v;
    }
    for (Mask rest = choices[vertex]; rest; rest = removeFirst(rest)) {
        Mask colour = 1u << first(rest);
        Graph child = choices;
        for (Mask neighbours = graph[vertex]; neighbours; neighbours = removeFirst(neighbours)) {
            child[first(neighbours)] &= ~colour;
        }
        if (extendColouring(graph, left ^ (1u << vertex), child)) return true;
    }
    return false;
}

bool colourable(const Graph &graph, int n, int colours) {
    Graph choices{};
    choices.fill(all(colours));
    return extendColouring(graph, all(n), choices);
}

bool connected(const Graph &graph, int n) {
    Mask seen = 1, front = 1;
    while (front) {
        Mask neighbours = 0;
        for (Mask rest = front; rest; rest = removeFirst(rest)) neighbours |= graph[first(rest)];
        front = neighbours & ~seen;
        seen |= front;
    }
    return seen == all(n);
}

std::uint64_t mix(std::uint64_t x) {
    x ^= x >> 30;
    x *= UINT64_C(0xbf58476d1ce4e5b9);
    x ^= x >> 27;
    x *= UINT64_C(0x94d049bb133111eb);
    return x ^ (x >> 31);
}

// Hash values only reject impossible matches. A successful bijection is
// required before any labelled representative can be discarded.
Keys vertexKeys(const Graph &graph, int n) {
    Keys keys{}, next{};
    for (int v = 0; v < n; ++v) keys[v] = mix(1 + std::popcount(graph[v]));
    for (int round = 0; round < 4; ++round) {
        for (int v = 0; v < n; ++v) {
            std::uint64_t sum = 0;
            for (Mask rest = graph[v]; rest; rest = removeFirst(rest)) sum += keys[first(rest)];
            next[v] = mix(sum + mix(1 + keys[v]));
        }
        keys = next;
    }
    return keys;
}

bool findIsomorphism(const Graph &leftGraph, const Graph &rightGraph, const Graph &candidates,
                     Mask left, Mask available, std::array<int, capacity> &mapping, int n) {
    if (left == 0) return true;
    int vertex = -1, best = n + 1;
    Mask options = 0;
    for (Mask rest = left; rest; rest = removeFirst(rest)) {
        int v = first(rest);
        Mask possible = candidates[v] & available;
        for (Mask assigned = all(n) ^ left; assigned; assigned = removeFirst(assigned)) {
            int u = first(assigned);
            Mask neighbours = rightGraph[mapping[u]];
            possible &= (leftGraph[v] & (1u << u)) ? neighbours : ~neighbours;
        }
        int count = std::popcount(possible);
        if (count == 0) return false;
        if (count < best) {
            best = count;
            vertex = v;
            options = possible;
        }
    }
    for (Mask rest = options; rest; rest = removeFirst(rest)) {
        int image = first(rest);
        mapping[vertex] = image;
        if (findIsomorphism(leftGraph, rightGraph, candidates, left ^ (1u << vertex),
                            available ^ (1u << image), mapping, n)) return true;
    }
    return false;
}

struct Representative {
    Graph graph;
    Keys keys;
};

class Classes {
    int n;
    std::unordered_map<std::uint64_t, std::vector<std::size_t>> buckets;

public:
    std::vector<Representative> graphs;
    explicit Classes(int order) : n(order) {}

    void insert(const Graph &graph) {
        Keys keys = vertexKeys(graph, n);
        std::uint64_t sum = 0;
        for (int i = 0; i < n; ++i) sum += keys[i];
        auto &bucket = buckets[sum];
        for (std::size_t index : bucket) {
            auto &stored = graphs[index];
            Graph candidates{};
            for (int v = 0; v < n; ++v) {
                for (int w = 0; w < n; ++w) {
                    if (keys[v] == stored.keys[w]) candidates[v] |= 1u << w;
                }
            }
            std::array<int, capacity> mapping{};
            if (findIsomorphism(graph, stored.graph, candidates, all(n), all(n), mapping, n)) return;
        }
        bucket.push_back(graphs.size());
        graphs.push_back({graph, keys});
    }
};

Classes oneVertexExtensions(const Classes &smaller, int n) {
    Classes graphs(n);
    for (const auto &item : smaller.graphs) {
        for (Mask set = 0; set <= all(n - 1); ++set) {
            if (!triangleFree(item.graph, set)) continue;
            Graph extended = item.graph;
            for (Mask rest = set; rest; rest = removeFirst(rest)) addEdge(extended, n - 1, first(rest));
            graphs.insert(extended);
        }
    }
    return graphs;
}

std::vector<Mask> maximalTriangleFreeSets(const Graph &base, int n) {
    std::vector<Mask> choices;
    for (Mask set = 1; set <= all(n); ++set) {
        if (!triangleFree(base, set)) continue;
        bool maximal = true;
        for (Mask rest = all(n) ^ set; rest; rest = removeFirst(rest)) {
            if (independent(base, base[first(rest)] & set)) {
                maximal = false;
                break;
            }
        }
        if (maximal) choices.push_back(set);
    }
    return choices;
}

void extendTriple(const Graph &base, int m, Classes &maxima) {
    auto sets = maximalTriangleFreeSets(base, m);
    for (std::size_t i = 0; i < sets.size(); ++i) {
        for (std::size_t j = i; j < sets.size(); ++j) {
            if (independent(base, sets[i] & sets[j])) continue;
            for (std::size_t k = j; k < sets.size(); ++k) {
                if (independent(base, sets[i] & sets[k]) || independent(base, sets[j] & sets[k])) continue;
                Graph graph = base;
                std::array<Mask, 3> neighbourhoods{sets[i], sets[j], sets[k]};
                for (int t = 0; t < 3; ++t) {
                    for (Mask rest = neighbourhoods[t]; rest; rest = removeFirst(rest)) {
                        addEdge(graph, m + t, first(rest));
                    }
                }
                if (saturated(graph, m + 3)) maxima.insert(graph);
            }
        }
    }
}

void classify(const Classes &bases, int n) {
    int m = n - 3;
    Classes maxima(n), positive(n);
    std::size_t viableBases = 0, positiveMaxima = 0;
    for (const auto &item : bases.graphs) {
        if (colourable(item.graph, m, 3)) continue;
        ++viableBases;
        extendTriple(item.graph, m, maxima);
    }
    for (const auto &item : maxima.graphs) {
        if (colourable(item.graph, n, 4)) continue;
        positive.insert(item.graph);
        ++positiveMaxima;
    }
    std::cout << "order " << n << ", eligible bases " << viableBases
              << ", maximal candidates " << maxima.graphs.size()
              << ", positive maximal graphs " << positiveMaxima << std::endl;
    std::map<int, unsigned> totals, connectedTotals;
    for (std::size_t i = 0; i < positive.graphs.size(); ++i) {
        Graph graph = positive.graphs[i].graph;  // Insertion can reallocate the vector.
        if (!fourFree(graph) || !colourable(graph, n, 5)) throw std::runtime_error("positive witness check failed");
        int degrees = 0;
        for (Mask row : graph) degrees += std::popcount(row);
        ++totals[degrees / 2];
        if (connected(graph, n)) ++connectedTotals[degrees / 2];
        for (int v = 0; v < n; ++v) {
            for (int u = 0; u < v; ++u) {
                if ((graph[v] & (1u << u)) == 0) continue;
                Graph subgraph = graph;
                subgraph[u] ^= 1u << v;
                subgraph[v] ^= 1u << u;
                if (!colourable(subgraph, n, 4)) positive.insert(subgraph);
            }
        }
    }
    unsigned connectedCount = 0;
    for (auto [edges, count] : totals) {
        connectedCount += connectedTotals[edges];
        std::cout << "order " << n << ", edges " << edges << ", all " << count
                  << ", connected " << connectedTotals[edges] << '\n';
    }
    std::cout << "order " << n << ", all positive " << positive.graphs.size()
              << ", connected positive " << connectedCount << std::endl;
}

int main() {
    Classes bases(1);
    bases.insert(Graph{});
    for (int n = 1; n <= 9; ++n) {
        if (n >= 2) bases = oneVertexExtensions(bases, n);
        for (const auto &item : bases.graphs) {
            if (!colourable(item.graph, n, 4)) throw std::runtime_error("small order positive");
        }
        std::cout << "order " << n << ", K4-free " << bases.graphs.size() << ", all positive 0" << std::endl;
        if (n >= 7) classify(bases, n + 3);
    }
}
