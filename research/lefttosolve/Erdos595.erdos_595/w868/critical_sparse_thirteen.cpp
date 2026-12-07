// Direct exclusion of a 13-vertex K4-free graph with minimum degree four,
// at most 29 edges, and chromatic number at least five. No external graph input.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <functional>
#include <iostream>
#include <map>
#include <stdexcept>
#include <unordered_map>
#include <vector>

using Mask = unsigned;
using Graph = std::array<Mask, 13>;
using Partition = std::vector<Mask>;
using Word = std::uint64_t;
constexpr Mask full(int n) { return (1u << n) - 1; }
int first(Mask set) { return std::countr_zero(set); }
Mask tail(Mask set) { return set & (set - 1); }

void join(Graph &graph, int v, int w) {
    graph[v] |= 1u << w;
    graph[w] |= 1u << v;
}

int size(const Graph &graph) {
    int total = 0;
    for (Mask row : graph) total += std::popcount(row);
    return total / 2;
}

bool independent(const Graph &graph, Mask set) {
    for (Mask rest = set; rest; rest = tail(rest)) {
        if (graph[first(rest)] & set) return false;
    }
    return true;
}

bool triangleFree(const Graph &graph, Mask set) {
    for (Mask rest = set; rest; rest = tail(rest)) {
        if (!independent(graph, graph[first(rest)] & set)) return false;
    }
    return true;
}

// Produce a canonical upper-triangular adjacency word for graphs of order at
// most nine. Refine each cell by degrees into every existing ordered cell.
// If refinement stalls, individualize every choice in a smallest tied cell.
Word canonical(const Graph &graph, Partition cells) {
    for (;;) {
        Partition refined;
        for (Mask cell : cells) {
            std::map<Word, Mask> parts;
            for (Mask rest = cell; rest; rest = tail(rest)) {
                int v = first(rest);
                Word signature = 0;
                for (Mask target : cells) {
                    signature = (signature << 4) | std::popcount(graph[v] & target);
                }
                parts[signature] |= 1u << v;
            }
            for (const auto &part : parts) refined.push_back(part.second);
        }
        if (cells.size() == refined.size()) break;
        cells = std::move(refined);
    }
    int chosen = -1;
    for (int i = 0; i < static_cast<int>(cells.size()); ++i) {
        int count = std::popcount(cells[i]);
        if (count > 1 && (chosen < 0 || count < std::popcount(cells[chosen]))) chosen = i;
    }
    if (chosen < 0) {
        Word word = 0;
        for (std::size_t j = 0; j < cells.size(); ++j) {
            for (std::size_t i = 0; i < j; ++i) {
                word = (word << 1) | ((graph[first(cells[j])] & cells[i]) != 0);
            }
        }
        return word;
    }
    Word best = UINT64_MAX;
    Mask tried = 0;
    for (Mask rest = cells[chosen]; rest; rest = tail(rest)) {
        int v = first(rest);
        Mask vertex = 1u << v;
        // Adjacent or nonadjacent twins can be interchanged by a transposition.
        bool twin = false;
        for (Mask prior = tried; prior; prior = tail(prior)) {
            int w = first(prior);
            if (((graph[v] ^ graph[w]) & ~(vertex | (1u << w))) == 0) twin = true;
        }
        if (twin) continue;
        tried |= vertex;
        Partition child = cells;
        child[chosen] = vertex;
        child.insert(child.begin() + chosen + 1, cells[chosen] ^ vertex);
        best = std::min(best, canonical(graph, std::move(child)));
    }
    return best;
}

using Catalogue = std::unordered_map<Word, Graph>;
Catalogue extend(const Catalogue &previous, int n) {
    Catalogue next;
    for (const auto &record : previous) {
        const Graph &base = record.second;
        int edges = size(base);
        for (Mask set = 0; set <= full(n - 1); ++set) {
            if (n == 9 && edges + std::popcount(set) > 13) continue;
            if (!triangleFree(base, set)) continue;
            Graph graph = base;
            for (Mask rest = set; rest; rest = tail(rest)) join(graph, n - 1, first(rest));
            next.try_emplace(canonical(graph, {full(n)}), graph);
        }
    }
    return next;
}

using Colouring = std::array<Mask, 4>;

// Colour names are introduced in order of first occurrence, so each proper
// partition into up to four independent sets is returned exactly once.
template <typename Action>
bool visitColourings(const Graph &graph, int n, int v, int used, Colouring &colours, Action &action) {
    if (v == n) return action(colours, used);
    for (int c = 0; c < std::min(4, used + 1); ++c) {
        if (graph[v] & colours[c]) continue;
        colours[c] |= 1u << v;
        bool stop = visitColourings(graph, n, v + 1, std::max(used, c + 1), colours, action);
        colours[c] ^= 1u << v;
        if (stop) return true;
    }
    return false;
}

bool fourColourable(const Graph &graph) {
    Colouring colours{};
    auto found = [](const Colouring &, int) { return true; };
    return visitColourings(graph, 13, 0, 0, colours, found);
}

bool hitsAllColours(Mask set, const Colouring &colours) {
    for (Mask colour : colours) if (!(colour & set)) return false;
    return true;
}

struct Counts {
    std::map<int, unsigned> independentBases, antineighbourBases;
    Word independentNodes = 0, independentCovers = 0;
    Word denseIncidences = 0, denseCandidates = 0;
};

void independentFour(const Graph &base, Counts &counts) {
    int edges = size(base);
    std::vector<Colouring> colourings;
    Colouring colours{};
    auto collect = [&](const Colouring &c, int used) {
        if (used < 4) return true;
        colourings.push_back(c);
        return false;
    };
    if (visitColourings(base, 9, 0, 0, colours, collect)) return;
    ++counts.independentBases[edges];
    Mask forced = 0;
    for (int v = 0; v < 9; ++v) if (!base[v]) forced |= 1u << v;
    std::vector<Mask> choices;
    for (Mask set = 0; set <= full(9); ++set) {
        if ((set & forced) != forced || std::popcount(set) < 4) continue;
        if (std::popcount(set) + edges + 12 > 29 || !triangleFree(base, set)) continue;
        choices.push_back(set);
    }
    std::vector<unsigned> unhit;
    for (unsigned i = 0; i < colourings.size(); ++i) unhit.push_back(i);
    std::function<void(int, int, const std::vector<unsigned>&)> search =
      [&](int depth, int remaining, const std::vector<unsigned> &open) {
        ++counts.independentNodes;
        if (open.empty()) {
            ++counts.independentCovers;
            return;
        }
        if (depth == 4) return;
        std::vector<Mask> options;
        // Every completion must block the first still-extendible base colouring.
        // Previous neighbourhoods miss this colouring and cannot be selected again.
        for (Mask set : choices) {
            if (std::popcount(set) + 4 * (3 - depth) <= remaining
                && hitsAllColours(set, colourings[open.front()])) options.push_back(set);
        }
        for (Mask set : options) {
            std::vector<unsigned> next;
            for (unsigned i : open) if (!hitsAllColours(set, colourings[i])) next.push_back(i);
            search(depth + 1, remaining - std::popcount(set), next);
        }
    };
    search(0, 29 - edges, unhit);
}

void smallIndependence(const Graph &base, const std::vector<Graph> &rims, Counts &counts) {
    for (Mask set = 0; set <= full(8); ++set) {
        if (std::popcount(set) == 3 && independent(base, set)) return;
    }
    ++counts.antineighbourBases[size(base)];
    // 0,...,7 are the nonneighbours of the degree-four vertex 12.
    // Its four neighbours are 8,...,11 and induce a triangle-free rim.
    for (const Graph &rim : rims) {
        int budget = 29 - size(base) - 4 - size(rim);
        std::array<int,5> need{};
        for (int i = 3; i >= 0; --i) need[i] = need[i+1] + 3 - std::popcount(rim[i]);
        if (need[0] > budget) continue;
        std::array<Mask,4> sets{};
        std::function<void(int,int)> attach = [&](int i, int remaining) {
            if (i == 4) {
                ++counts.denseIncidences;
                Graph graph = base;
                for (int x = 0; x < 4; ++x) {
                    join(graph, 12, 8+x);
                    for (Mask rest = sets[x]; rest; rest = tail(rest)) join(graph, 8+x, first(rest));
                    for (int y = 0; y < x; ++y) if (rim[x] & (1u << y)) join(graph, 8+x, 8+y);
                }
                for (Mask row : graph) if (std::popcount(row) < 4) return;
                ++counts.denseCandidates;
                if (!fourColourable(graph)) throw std::runtime_error("positive dense-case candidate");
                return;
            }
            for (Mask set = 0; set <= full(8); ++set) {
                auto count = std::popcount(set);
                if (count < 3 - std::popcount(rim[i]) || count + need[i+1] > remaining) continue;
                if (!triangleFree(base, set)) continue;
                bool admissible = true;
                for (int j = 0; j < i; ++j) {
                    if ((rim[i] & (1u << j)) && !independent(base, set & sets[j])) admissible = false;
                }
                if (!admissible) continue;
                sets[i] = set;
                attach(i + 1, remaining - count);
            }
        };
        attach(0, budget);
    }
}

int main() {
    Catalogue bases;
    bases.emplace(0, Graph{});
    std::vector<Graph> rims;
    Counts counts;
    for (int n = 2; n <= 9; ++n) {
        bases = extend(bases, n);
        if (n == 4) {
            for (const auto &p : bases) if (triangleFree(p.second, full(4))) rims.push_back(p.second);
        }
        if (n == 8) for (const auto &p : bases) smallIndependence(p.second, rims, counts);
        if (n == 9) for (const auto &p : bases) independentFour(p.second, counts);
    }
    for (auto [edges, n] : counts.independentBases) std::cout << "independent-four base edges " << edges << ", shapes " << n << '\n';
    for (auto [edges, n] : counts.antineighbourBases) std::cout << "eight antineighbours edges " << edges << ", shapes " << n << '\n';
    std::cout << "four-neighbour triangle-free rim shapes " << rims.size() << '\n';
    std::cout << "independent-four search nodes " << counts.independentNodes << ", nonextendible covers " << counts.independentCovers << '\n';
    std::cout << "cross-incidence assignments " << counts.denseIncidences << ", minimum-degree-four colourings " << counts.denseCandidates << '\n';
    if (counts.independentCovers != 0) throw std::runtime_error("rainbow cover reached");
}
