// Emit deterministic split hints. Every point forced by a singleton is omitted
// from the transcript and must be recovered by independent geometric propagation.
#define main archived_w04_main
#include "upstream/search.cpp"
#undef main
#include <filesystem>
#include <fstream>

void trace(const State& state, const RowIds& open, int depth, std::ofstream& out,
           Counts& count) {
    if (depth >= board || open.empty()) throw std::runtime_error("unrefuted board");
    ++count.nodes;
    count.max_depth = std::max(count.max_depth, depth);
    int best = 16;
    int selected = -1;
    for (auto id : open) {
        const auto valid = eligible(rows[id], state);
        int size = 0, highest = -1;
        for (int k = 0; k < blocks; ++k) {
            size += std::popcount(valid[k]);
            if (valid[k]) highest = 64*k + 63 - std::countl_zero(valid[k]);
        }
        if (size == 0) {
            out.put(static_cast<char>(255));
            ++count.conflicts;
            return;
        }
        if (size < best) {
            best = size;
            selected = highest;
        }
    }
    if (selected < 0 || selected >= board) throw std::runtime_error("invalid split");
    RowIds after;
    after.reserve(open.size());
    for (auto id : open) {
        if (!has(rows[id].points, selected)) after.push_back(id);
    }
    if (best == 1) {
        ++count.forces;
        trace(mark_red(state, selected), after, depth+1, out, count);
        return;
    }
    out.put(static_cast<char>(selected));
    ++count.splits;
    trace(mark_red(state, selected), after, depth+1, out, count);
    auto blue = state;
    exclude(blue.possible, selected);
    trace(blue, open, depth+1, out, count);
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::runtime_error("expected output directory");
    std::filesystem::create_directories(argv[1]);
    make_rows();
    int identifier;
    while (std::cin >> identifier) {
        State state;
        for (auto& x : state.red) std::cin >> x;
        for (auto& x : state.possible) std::cin >> x;
        if (!std::cin) return 2;
        RowIds open;
        for (size_t id = 0; id < rows.size(); ++id) {
            if (!hits(rows[id].points, state.red)) open.push_back(id);
        }
        auto filename = std::filesystem::path(argv[1]) / std::to_string(identifier);
        Counts counts;
        std::ofstream out(filename, std::ios::binary);
        trace(state, open, 0, out, counts);
        out.close();
        if (!out || counts.splits+1 != counts.conflicts ||
            std::filesystem::file_size(filename) != 2*counts.conflicts-1) return 3;
        std::cout << identifier << ' ' << counts.splits << ' ' << counts.conflicts << ' '
                  << counts.forces << ' ' << counts.max_depth << '\n' << std::flush;
    }
}
