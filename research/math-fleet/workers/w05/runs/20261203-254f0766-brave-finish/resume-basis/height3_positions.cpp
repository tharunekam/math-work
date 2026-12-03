// Exact domain search for the normalized rank-three cover model.
// Arguments: stage, window width, arc threshold, node cap, stronger forbidden differences.
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <set>
#include <vector>

using Word = std::uint64_t;
constexpr int max_words = 5;
constexpr int max_width = 256;

struct Domain {
    std::array<Word, max_words> words{};
};
struct State {
    std::array<Domain, max_width> domains;
};

int stage, width, words, labels, arc_threshold;
std::uint64_t nodes, search_limit;
std::vector<int> residuals;
std::set<int> prohibited;
std::vector<Domain> compatible;
std::vector<int> same_center;

std::size_t table_index(int displacement, int label) {
    return static_cast<std::size_t>(displacement + width) * labels + label;
}

int domain_size(const Domain& domain) {
    int count = 0;
    for (int z = 0; z < words; ++z) count += std::popcount(domain.words[z]);
    return count;
}

// A zero domain encodes a target already satisfied by an explicitly chosen center.
// A newly emptied unresolved domain kills its branch before recursion.
bool choose_center(const State& state, State& child, int target, int label) {
    for (int u = 0; u < width; ++u) {
        auto index = table_index(u - target, label);
        int equal = same_center[index];
        const auto& previous = state.domains[u].words;
        if (equal >= 0 && ((previous[equal / 64] >> (equal % 64)) & 1)) continue;
        Word old = 0, remaining = 0;
        for (int z = 0; z < words; ++z) {
            old |= previous[z];
            child.domains[u].words[z] = previous[z] & compatible[index].words[z];
            remaining |= child.domains[u].words[z];
        }
        if (old && !remaining) return false;
    }
    return true;
}

bool prune_unsupported_labels(State& state) {
    for (int u = 0; u < width; ++u) {
        int count = domain_size(state.domains[u]);
        if (!count || count > arc_threshold) continue;
        std::array<int, 16> active{};
        int length = 0;
        for (int z = 0; z < words; ++z) {
            for (Word bits = state.domains[u].words[z]; bits; bits &= bits - 1) {
                active[length++] = 64*z + std::countr_zero(bits);
            }
        }
        for (int v = 0; v < width; ++v) {
            Word old = 0, remaining = 0;
            for (int z = 0; z < words; ++z) {
                Word support = 0;
                for (int i = 0; i < length; ++i) {
                    support |= compatible[table_index(v - u, active[i])].words[z];
                }
                auto& current = state.domains[v].words[z];
                old |= current;
                current &= support;
                remaining |= current;
            }
            if (old && !remaining) return false;
        }
    }
    return true;
}

bool feasible(const State& state) {
    if (++nodes > search_limit) {
        std::cout << "cutoff " << nodes << '\n';
        std::exit(3);
    }
    int best = -1, minimum = labels + 1;
    for (int t = 0; t < width; ++t) {
        int count = domain_size(state.domains[t]);
        if (count && count < minimum) {
            best = t;
            minimum = count;
        }
    }
    if (best < 0) return true;
    for (int z = 0; z < words; ++z) {
        for (Word bits = state.domains[best].words[z]; bits; bits &= bits - 1) {
            int label = 64*z + std::countr_zero(bits);
            State child;
            if (!choose_center(state, child, best, label)) continue;
            if (arc_threshold && !prune_unsupported_labels(child)) continue;
            if (feasible(child)) return true;
        }
    }
    return false;
}

void prepare_labels(bool strengthen) {
    std::set<int> protected_masks{0}, binary_residuals{0};
    for (int i = 0; i <= stage; ++i) {
        binary_residuals.insert(1 << i);
        for (int j = i; j <= stage; ++j) binary_residuals.insert((1 << i) + (1 << j));
        if (i == stage) continue;
        protected_masks.insert(1 << i);
        for (int j = i+1; j < stage; ++j) protected_masks.insert((1 << i) + (1 << j));
    }
    for (int a : protected_masks) {
        for (int b : protected_masks) if (a > b) prohibited.insert(a - b);
        if (!strengthen) continue;
        int protected_size = std::popcount(static_cast<unsigned>(a));
        for (int b : binary_residuals) {
            int residual_size = b == (1 << (stage+1)) ? 2 : std::popcount(static_cast<unsigned>(b));
            if (a != b && residual_size <= protected_size) prohibited.insert(std::abs(a - b));
        }
    }
    residuals.assign(binary_residuals.begin(), binary_residuals.end());
    labels = static_cast<int>(residuals.size());
    words = (labels + 63)/64;
}

int main(int argc, char** argv) {
    if (argc < 3) return 1;
    stage = std::atoi(argv[1]);
    width = std::atoi(argv[2]);
    arc_threshold = argc > 3 ? std::atoi(argv[3]) : 0;
    search_limit = argc > 4 ? std::strtoull(argv[4], nullptr, 10) : 1000000000ULL;
    if (stage < 3 || stage > 23 || width < 1 || width > max_width || arc_threshold < 0 || arc_threshold > 16) return 1;
    prepare_labels(argc > 5 && std::atoi(argv[5]));
    if (words > max_words) return 1;
    compatible.resize((2*width + 1)*labels);
    same_center.assign(compatible.size(), -1);
    for (int d = -width; d <= width; ++d) {
        for (int a = 0; a < labels; ++a) {
            auto index = table_index(d, a);
            for (int b = 0; b < labels; ++b) {
                int diff = d + residuals[a] - residuals[b];
                if (!diff) same_center[index] = b;
                if (!diff || !prohibited.count(std::abs(diff))) {
                    compatible[index].words[b/64] |= Word(1) << (b%64);
                }
            }
        }
    }
    State initial;
    for (int t = 0; t < width; ++t) {
        for (int a = 0; a < labels; ++a) initial.domains[t].words[a/64] |= Word(1) << (a%64);
    }
    auto start = std::chrono::steady_clock::now();
    bool result = feasible(initial);
    auto ms = std::chrono::duration_cast<std::chrono::milliseconds>(std::chrono::steady_clock::now() - start);
    std::cout << "s=" << stage << " W=" << width << " feasible=" << result << " nodes=" << nodes << " ms=" << ms.count() << '\n';
}
