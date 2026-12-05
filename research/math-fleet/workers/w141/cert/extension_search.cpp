#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>

using Mask = std::uint32_t;
using Graph = std::array<Mask, 20>;

int order;
std::uint64_t states, shortages, rejected, completions;
constexpr Mask bit(int i) { return Mask{1} << i; }
int pop(Mask m) { return std::popcount(m); }
int first(Mask m) { return std::countr_zero(m); }

void join(Graph& graph, int a, int b) {
    graph[a] |= bit(b);
    graph[b] |= bit(a);
}

void path_ends(const Graph& graph, int tip, Mask seen, int distance, Mask& forbidden) {
    Mask next = graph[tip] & ~seen;
    if (distance == 2 || distance == 6) forbidden |= next;
    if (distance == 6) return;
    while (next) {
        int v = first(next);
        next &= ~bit(v);
        path_ends(graph, v, seen | bit(v), distance + 1, forbidden);
    }
}

Mask legal_edges(const Graph& graph, int v, Mask underfull) {
    Mask forbidden = 0;
    path_ends(graph, v, bit(v), 0, forbidden);
    return underfull & ~graph[v] & ~bit(v) & ~forbidden;
}

void search(const Graph& graph);

void saturate(const Graph& graph, int vertex, Mask candidates, int needed) {
    if (needed == 0) {
        search(graph);
        return;
    }
    if (pop(candidates) < needed) return;
    // Candidates in a twin class can be permuted while fixing every other vertex.
    // For this branch it suffices to select the first k in each class.
    int chosen = first(candidates);
    Mask twins = 0;
    for (Mask m = candidates; m; m &= m - 1) {
        int v = first(m);
        if (graph[v] == graph[chosen]) twins |= bit(v);
    }
    Mask rest = candidates & ~twins;
    saturate(graph, vertex, rest, needed);
    Graph extended = graph;
    for (int taken = 1; twins && taken <= needed; ++taken) {
        int v = first(twins);
        twins &= ~bit(v);
        Mask allowed = legal_edges(extended, vertex, bit(v));
        if (!(allowed & bit(v))) {
            ++rejected;
            break;
        }
        join(extended, vertex, v);
        saturate(extended, vertex, rest, needed - taken);
    }
}

void search(const Graph& graph) {
    ++states;
    Mask underfull = 0;
    for (int i = 0; i < order; ++i) if (pop(graph[i]) < 4) underfull |= bit(i);
    if (underfull == 0) {
        ++completions;
        std::cout << "complete";
        for (int i = 0; i < order; ++i) std::cout << ' ' << graph[i];
        std::cout << std::endl;
        return;
    }
    int choice = -1, best_slack = 100;
    Mask best = 0;
    for (Mask m = underfull; m; m &= m - 1) {
        int i = first(m);
        Mask legal = legal_edges(graph, i, underfull);
        int slack = pop(legal) - (4 - pop(graph[i]));
        if (slack < 0) {
            ++shortages;
            return;
        }
        if (slack < best_slack) {
            choice = i;
            best_slack = slack;
            best = legal;
        }
    }
    saturate(graph, choice, best, 4 - pop(graph[choice]));
}

Graph initial(int matching) {
    Graph graph{};
    for (int v = 1; v <= 4; ++v) join(graph, 0, v);
    for (int i = 0; i < matching; ++i) join(graph, 2*i+1, 2*i+2);
    int fresh = 5;
    for (int v = 1; v <= 4; ++v) {
        while (pop(graph[v]) < 4) {
            if (fresh >= order) throw std::logic_error("template exceeds order");
            join(graph, v, fresh++);
        }
    }
    return graph;
}

int main(int argc, char** argv) {
    if (argc != 3) return 2;
    order = std::stoi(argv[1]);
    int matching = std::stoi(argv[2]);
    if (order < 13 || order > 20 || matching < 0 || matching > 2) return 2;
    auto start = std::chrono::steady_clock::now();
    if (17 - matching * 2 <= order) search(initial(matching));
    auto elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count();
    std::cout << "order=" << order << " matching=" << matching
              << " states=" << states << " shortage_leaves=" << shortages
              << " rejected_extensions=" << rejected << " completions=" << completions
              << " seconds=" << elapsed << std::endl;
    return completions ? 1 : 0;
}
