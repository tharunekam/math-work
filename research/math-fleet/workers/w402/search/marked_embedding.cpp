// Return explicit, mark-preserving injections of one positive-edge graph into another.
// Every successful injection is checked independently and by the Lean kernel.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <unordered_map>
#include <vector>

using Word = std::uint32_t;
constexpr int capacity = 21;
using Graph = std::array<Word, capacity>;
using Degrees = std::array<int, capacity>;
using Map = std::array<int, capacity>;
constexpr Word bit(int i) { return Word(1) << i; }

struct GraphData {
    int n, edges = 0, triangles = 0;
    Graph adj{};
    Degrees degree{}, localTriangles{};
    std::array<Word, capacity + 1> atLeast{};
    std::array<int, capacity + 1> degreeCount{};
    std::array<Degrees, 2> distance{};
    std::array<std::array<Word, capacity + 1>, 2> ball{};

    GraphData(int n, const Word* rows) : n(n) {
        std::copy_n(rows, n, adj.begin());
        for (int i = 0; i < n; ++i) {
            degree[i] = std::popcount(adj[i]);
            edges += degree[i];
            for (int d = 0; d <= degree[i]; ++d) {
                atLeast[d] |= bit(i);
                if (i >= 2) ++degreeCount[d];
            }
            for (Word s = adj[i]; s; s &= s - 1)
                localTriangles[i] += std::popcount(adj[i] & adj[std::countr_zero(s)]);
            triangles += localTriangles[i];
        }
        for (int m = 0; m < 2; ++m) {
            Word reached = bit(m), frontier = reached;
            distance[m].fill(capacity);
            distance[m][m] = 0;
            for (int d = 0; d <= capacity; ++d) {
                ball[m][d] = reached;
                Word successors = 0;
                for (Word s = frontier; s; s &= s - 1)
                    successors |= adj[std::countr_zero(s)];
                frontier = successors & ~reached;
                for (Word s = frontier; s; s &= s - 1)
                    distance[m][std::countr_zero(s)] = d + 1;
                reached |= frontier;
            }
            // No distance is asserted for a pattern vertex in another component.
            ball[m][capacity] = bit(n) - 1;
        }
    }
};

struct Pattern {
    int id;
    GraphData data;
};
std::vector<Pattern> certified;

bool extend(const GraphData& pattern, const GraphData& host, Word rest, Word free,
            Graph domains, int* output, int& budget) {
    if (!rest) return true;
    if (--budget < 0) return false;
    int pivot = -1, count = capacity + 1;
    for (Word s = rest; s; s &= s - 1) {
        int v = std::countr_zero(s);
        int choices = std::popcount(domains[v] & free);
        if (!choices) return false;
        if (choices < count) { pivot = v; count = choices; }
    }
    rest ^= bit(pivot);
    for (Word s = domains[pivot] & free; s; s &= s - 1) {
        int image = std::countr_zero(s);
        Graph next = domains;
        for (Word t = pattern.adj[pivot] & rest; t; t &= t - 1)
            next[std::countr_zero(t)] &= host.adj[image];
        output[pivot] = image;
        if (extend(pattern, host, rest, free ^ bit(image), next, output, budget)) return true;
        if (budget < 0) break;
    }
    return false;
}

bool embeds(const GraphData& p, const GraphData& h, int* output, int budget) {
    if (p.n > h.n || p.edges > h.edges || p.triangles > h.triangles) return false;
    if ((p.adj[0] & bit(1)) && !(h.adj[0] & bit(1))) return false;
    for (int i = 0; i < 2; ++i)
        if (p.degree[i] > h.degree[i] || p.localTriangles[i] > h.localTriangles[i]) return false;
    for (int d = 1; d <= capacity && p.degreeCount[d]; ++d)
        if (p.degreeCount[d] > h.degreeCount[d]) return false;
    if (h.distance[0][1] > p.distance[0][1]) return false;

    output[0] = 0;
    output[1] = 1;
    const Word free = (bit(h.n) - 1) & ~Word(3);
    Graph domains{};
    for (int i = 2; i < p.n; ++i) {
        Word candidates = h.atLeast[p.degree[i]] & free;
        for (int m = 0; m < 2; ++m) {
            candidates &= h.ball[m][p.distance[m][i]];
            if (p.adj[i] & bit(m)) candidates &= h.adj[m];
        }
        if (p.localTriangles[i])
            for (Word s = candidates; s; s &= s - 1) {
                int v = std::countr_zero(s);
                if (p.localTriangles[i] > h.localTriangles[v]) candidates &= ~bit(v);
            }
        if (!candidates) return false;
        domains[i] = candidates;
    }
    return extend(p, h, (bit(p.n) - 1) & ~Word(3), free, domains, output, budget);
}

struct Lookup {
    std::size_t until = 0;
    int id = -1;
    Map image{};
};

struct Key {
    Graph adj{};
    int n;
    bool operator==(const Key&) const = default;
};

struct Hash {
    std::size_t operator()(const Key& key) const {
        std::size_t h = key.n;
        for (int i = 0; i < key.n; ++i) h = (h ^ key.adj[i]) * 1099511628211ULL;
        return h;
    }
};
std::unordered_map<Key, Lookup, Hash> cache;

extern "C" void register_row(int n, int id, const Word* graph) {
    certified.push_back({id, GraphData(n, graph)});
}

extern "C" int find_row(int n, const Word* graph, int* output, int budget) {
    Key key{{}, n};
    std::copy_n(graph, n, key.adj.begin());
    if (cache.size() > 150000) cache.clear();
    auto& old = cache[key];
    if (old.until < certified.size()) {
        GraphData host(n, graph);
        for (std::size_t i = certified.size(); i > old.until; --i) {
            const auto& pattern = certified[i - 1];
            if (embeds(pattern.data, host, output, budget)) {
                old.id = pattern.id;
                std::copy_n(output, pattern.data.n, old.image.begin());
                break;
            }
        }
        old.until = certified.size();
    }
    if (old.id >= 0) std::copy_n(old.image.begin(), n, output);
    return old.id;
}

int simple_path(const Word* graph, int target, int depth, Word visited, int* path) {
    const int tip = path[depth - 1];
    if (tip == target) return depth == 4 || depth == 8 || depth == 16 ? depth : 0;
    if (depth == 16) return 0;
    for (Word next = graph[tip] & ~visited; next; next &= next - 1) {
        int v = std::countr_zero(next);
        path[depth] = v;
        int found = simple_path(graph, target, depth + 1, visited | bit(v), path);
        if (found) return found;
    }
    return 0;
}

extern "C" int blocking_path(const Word* graph, int start, int end, int* path) {
    path[0] = start;
    return simple_path(graph, end, 1, bit(start), path);
}
