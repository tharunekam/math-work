// Return explicit, mark-preserving injections of one positive-edge graph into another.
// Every successful injection is checked independently and by the Lean kernel.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <deque>
#include <unordered_map>
#include <vector>

using Word = std::uint32_t;
constexpr int capacity = 21;
using Graph = std::array<Word, capacity>;
using Positions = std::array<std::uint8_t, capacity>;
constexpr Word bit(int i) { return Word(1) << i; }

struct GraphData {
    int n, edges = 0, triangles = 0;
    Graph adj{};
    Positions degree{};
    std::array<std::uint16_t, capacity> localTriangles{};
    std::array<Word, capacity + 1> atLeast{};
    std::array<std::uint8_t, capacity + 1> degreeCount{};
    std::array<Positions, 2> distance{};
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

// A marked subgraph cannot have more high-degree vertices, triangles, or vertices
// inside any specified collection of marked-radius balls than its host. These
// necessary conditions reject whole 64-pattern blocks before full embeddings.
constexpr int featureCount = 27;
using Features = std::array<unsigned, featureCount>;

Features features(const GraphData& g) {
    const Word ordinary = (bit(g.n) - 1) & ~Word(3);
    Features out{};
    int k = 0;
    out[k++] = g.n;
    out[k++] = std::min(g.edges / 2, 64);
    out[k++] = std::min(g.triangles / 6, capacity);
    out[k++] = g.degree[0];
    out[k++] = g.degree[1];
    out[k++] = std::min(g.localTriangles[0] / 2, capacity);
    out[k++] = std::min(g.localTriangles[1] / 2, capacity);
    out[k++] = capacity - g.distance[0][1];
    for (int d = 1; d <= 5; ++d) out[k++] = g.degreeCount[d];
    for (int m = 0; m < 2; ++m) {
        for (int r = 2; r <= 4; ++r)
            out[k++] = std::popcount(g.ball[m][r] & ordinary);
        out[k++] = std::popcount(g.ball[m][2] & ordinary & g.atLeast[3]);
    }
    for (auto [a, b] : {std::pair{1, 1}, {1, 2}, {2, 1}, {2, 2}, {2, 3}, {3, 2}})
        out[k++] = std::popcount(g.ball[0][a] & g.ball[1][b] & ordinary);
    return out;
}

using Block = std::uint64_t;
constexpr unsigned blockBits = 64;
struct FilterIndex {
    std::array<std::array<std::vector<Block>, 65>, featureCount> thresholds;

    void insert(std::size_t i, const GraphData& graph) {
        const auto value = features(graph);
        const auto chunk = i / blockBits;
        for (int f = 0; f < featureCount; ++f) {
            const unsigned maximum = f == 1 ? 64 : capacity;
            for (unsigned t = 0; t <= maximum; ++t) {
                auto& words = thresholds[f][t];
                if (words.size() <= chunk) words.resize(chunk + 1);
                if (value[f] <= t) words[chunk] |= Block(1) << (i % blockBits);
            }
        }
    }

    Block candidates(std::size_t chunk, const Features& host, Block mask) const {
        for (int f = 0; f < featureCount && mask; ++f)
            mask &= thresholds[f][host[f]][chunk];
        return mask;
    }
};
FilterIndex filterIndex;

struct Pattern {
    int id;
    GraphData data;
};
std::deque<Pattern> certified;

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
    Positions image{};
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

// The lookup cache does not affect the decreasing-order pattern scan. A
// smaller cap preserves the selected injection on memory-limited runners.
std::size_t cache_limit() {
    static const std::size_t value = []() -> std::size_t {
        if (const char* text = std::getenv("W402_LOOKUP_CACHE_LIMIT")) {
            char* end = nullptr;
            const auto n = std::strtoul(text, &end, 10);
            if (end != text && *end == 0 && n >= 1 && n <= 150000) return n;
        }
        return 150000;
    }();
    return value;
}

extern "C" void register_row(int n, int id, const Word* graph) {
    certified.push_back({id, GraphData(n, graph)});
    filterIndex.insert(certified.size() - 1, certified.back().data);
}

extern "C" int find_row(int n, const Word* graph, int* output, int budget) {
    Key key{{}, n};
    std::copy_n(graph, n, key.adj.begin());
    if (cache.size() > cache_limit()) cache.clear();
    auto& old = cache[key];
    if (old.until < certified.size()) {
        GraphData host(n, graph);
        const Features hostFeatures = features(host);
        const auto firstBlock = old.until / blockBits;
        const auto lastBlock = (certified.size() - 1) / blockBits;
        bool found = false;
        for (auto b = lastBlock + 1; b > firstBlock && !found; ) {
            --b;
            Block initial = ~Block(0);
            if (b == firstBlock) initial <<= old.until % blockBits;
            Block candidates = filterIndex.candidates(b, hostFeatures, initial);
            while (candidates) {
                const unsigned index = blockBits - 1 - std::countl_zero(candidates);
                candidates ^= Block(1) << index;
                const auto& pattern = certified[b * blockBits + index];
                if (embeds(pattern.data, host, output, budget)) {
                    old.id = pattern.id;
                    std::copy_n(output, pattern.data.n, old.image.begin());
                    found = true;
                    break;
                }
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

int search_marked_cycle(const Word* graph, int target, int minimum, int depth, Word visited, int* path) {
    const int current = path[depth - 1];
    if (current == target)
        return depth >= 3 && depth > minimum && (visited & 3) == 3 ? depth : 0;
    if (depth >= capacity) return 0;
    for (Word next = graph[current] & ~visited; next; next &= next - 1) {
        const int v = std::countr_zero(next);
        path[depth] = v;
        const int length = search_marked_cycle(graph, target, minimum, depth + 1, visited | bit(v), path);
        if (length) return length;
    }
    return 0;
}

// The closing edge is the proposed new edge. All old edges of the returned
// simple cycle are explicit input edges, and the path contains both marks.
extern "C" int longer_marked_cycle(const Word* graph, int u, int v, int minimum, int* path) {
    path[0] = u;
    return search_marked_cycle(graph, v, minimum, 1, bit(u), path);
}
