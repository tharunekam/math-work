"""Add the two vertical boundary chains to the horizontal event sweep.

All tiles have width strictly smaller than the board when this filter runs.
Their intersections with opposite borders therefore give two edge-disjoint
chains of vertical intervals, each covering the full board height. This is
a necessary projection condition; complete layouts still use the exact
coordinate checker. Optional minimum labels must come from an independent
proof or complete screen for the corresponding axis.
"""
from pathlib import Path
import sys


def generate(src):
    def once(old, new):
        nonlocal src
        if src.count(old) != 1:
            raise ValueError("unrecognized event solver: " + old)
        src = src.replace(old, new)
    once("    bool sweep(int row, Mask unused) {", """    // End times for two edge-disjoint chains on the vertical sides.
    // A state records no x-coordinate assumptions for the interior tiles.
    using SidePair = std::pair<int, int>;
    vector<SidePair> edges{{0, 0}};
    bool narrow_tiles = false;
    int minimum_side_label = 0;
    int minimum_end_label = 0;
    long long broken_boundaries = 0;

    bool advance_sides(int row, Mask chosen, Mask unused, vector<SidePair>& following) const {
        std::array<int, 64> ends{};
        int count = 0;
        for (Mask bits = chosen; bits; bits &= bits - 1) {
            int i = std::countr_zero(bits);
            int label = std::min(base_width[i], base_height[i]);
            if ((row == 0 || row + height[i] == side) && label < minimum_end_label)
                return false;
            if (label >= minimum_side_label) ends[count++] = row + height[i];
        }
        // A tile starting later belongs to the still-unused set. Any one side
        // must fill its remaining height using a subset in allowed orientations.
        WidthSet reachable;
        reachable.set(0);
        for (Mask bits = unused; bits; bits &= bits - 1) {
            int i = std::countr_zero(bits);
            if (std::min(base_width[i], base_height[i]) < minimum_side_label) continue;
            auto add = reachable << base_height[i];
            if (rotate && i != anchor) add |= reachable << base_width[i];
            reachable |= add;
        }
        auto accept = [&](int a, int b) {
            if (a <= side && b <= side && reachable[side - a] && reachable[side - b]) {
                if (a > b) std::swap(a, b);
                following.emplace_back(a, b);
            }
        };
        for (auto [a, b] : edges) {
            if (a > row) {
                accept(a, b);
            } else if (a == row && b > row) {
                for (int i = 0; i < count; ++i) accept(ends[i], b);
            } else if (a == row && b == row) {
                for (int i = 0; i < count; ++i)
                    for (int j = i + 1; j < count; ++j) accept(ends[i], ends[j]);
            }
        }
        std::sort(following.begin(), following.end());
        following.erase(std::unique(following.begin(), following.end()), following.end());
        return !following.empty();
    }

    bool sweep(int row, Mask unused) {""")
    once("        if (memo) dead.resize(1u<<18);", """        if (const char* p = std::getenv("VERTICAL_MIN_LABEL"))
            minimum_side_label = std::stoi(p);
        if (const char* p = std::getenv("HORIZONTAL_MIN_LABEL"))
            minimum_end_label = std::stoi(p);
        narrow_tiles = std::all_of(width.begin(), width.end(), [&](int w) { return w < side; }) &&
            std::all_of(height.begin(), height.end(), [&](int h) { return h < side; });
        if (memo && !narrow_tiles) dead.resize(1u<<18);""")
    once("bool can_cache=memo && row>0", "bool can_cache=!narrow_tiles && memo && row>0")
    once("            bool witness = can_continue && sweep(next,unused^chosen);", """            vector<SidePair> following;
            if (can_continue && narrow_tiles && !advance_sides(row, chosen, unused ^ chosen, following)) {
                can_continue = false;
                ++broken_boundaries;
            }
            if (narrow_tiles) edges.swap(following);
            bool witness = can_continue && sweep(next,unused^chosen);
            if (narrow_tiles) edges.swap(following);""")
    once('<<" dead_hits "<<s.cache_hits;', '<<" dead_hits "<<s.cache_hits<<" broken_boundaries "<<s.broken_boundaries;')
    return src


if __name__ == "__main__":
    Path(sys.argv[2]).write_text(generate(Path(sys.argv[1]).read_text()))
