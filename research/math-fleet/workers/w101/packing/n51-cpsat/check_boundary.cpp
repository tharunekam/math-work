// Exact integer boundary-topology enumeration for 9, 10 and 11 oblongs.
// Compile with g++ -O3 -std=c++17 and run the resulting executable.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <cstdlib>
#include <stdexcept>

constexpr int side = 126;
constexpr int max_label = 51;
constexpr int target = side * side / 2;
using Bits = unsigned __int128;
constexpr Bits full_row = (Bits(1) << side) - 1;

struct Tile { int k, w, h; };
struct Rect { Tile tile; int x, y; };
struct Counts {
    std::uint64_t areas = 0;
    std::array<std::uint64_t, 5> perimeter{}, nonoverlap{}, completions{};
};

class Sweep {
    int count;
    std::array<int, 52> prefix{};
    std::array<int, 11> labels{};
    std::array<Tile, 22> tiles{};
    std::array<int, 53> index{};
    std::array<int, 4> corners{};
    std::array<std::array<int, 3>, 4> middles{};
    // Clockwise from bottom: number of non-corner tiles on each edge.
    static constexpr std::array<std::array<int, 4>, 5> patterns{{
        {{1, 1, 1, 1}}, {{1, 1, 1, 2}}, {{1, 1, 1, 3}},
        {{1, 1, 2, 2}}, {{1, 2, 1, 2}}
    }};
    int pattern = 0;
    std::uint64_t subsequence_begin, subsequence_end;
    std::uint64_t visited = 0;
    int chosen_pattern;
    Counts stats;

    static int area(int k) { return k * (k + 1) / 2; }

    int span(int t, int edge) const {
        return edge % 2 == 0 ? tiles[t].w : tiles[t].h;
    }

    int size_orientation(int i, int length, int axis) const {
        const bool want_long = length == labels[i] + 1;
        return 2 * i + (want_long != (axis == 1));
    }

    static bool overlap(const Rect &a, const Rect &b) {
        return a.x < b.x + b.tile.w && b.x < a.x + a.tile.w &&
               a.y < b.y + b.tile.h && b.y < a.y + a.tile.h;
    }

    bool fill(std::array<Bits, side> &rows, int available) const {
        int y = 0;
        while (y < side && rows[y] == full_row) ++y;
        if (y == side) return available == 0;
        if (available == 0) return false;
        const Bits empty = full_row ^ rows[y];
        const auto low = static_cast<std::uint64_t>(empty);
        const int x = low ? __builtin_ctzll(low)
                          : 64 + __builtin_ctzll(static_cast<std::uint64_t>(empty >> 64));
        for (int rest = available; rest; rest &= rest - 1) {
            const int i = __builtin_ctz(rest);
            for (int rot = 0; rot < 2; ++rot) {
                const auto t = tiles[2 * i + rot];
                if (x + t.w > side || y + t.h > side) continue;
                const Bits mask = ((Bits(1) << t.w) - 1) << x;
                bool clear = true;
                for (int j = y; j < y + t.h; ++j) {
                    if (rows[j] & mask) { clear = false; break; }
                }
                if (!clear) continue;
                for (int j = y; j < y + t.h; ++j) rows[j] |= mask;
                if (fill(rows, available ^ (1 << i))) return true;
                for (int j = y; j < y + t.h; ++j) rows[j] ^= mask;
            }
        }
        return false;
    }

    void evaluate(int available) {
        ++stats.perimeter[pattern];
        const Tile bl = tiles[corners[0]], br = tiles[corners[1]];
        const Tile tr = tiles[corners[2]], tl = tiles[corners[3]];
        std::array<Rect, 10> rects{{
            {bl, 0, 0}, {br, side - br.w, 0}, {tr, side - tr.w, side - tr.h},
            {tl, 0, side - tl.h}
        }};
        int size = 4;
        const int starts[] = {bl.w, br.h, tl.w, bl.h};
        for (int edge = 0; edge < 4; ++edge) {
            int pos = starts[edge];
            for (int j = 0; j < patterns[pattern][edge]; ++j) {
                const Tile t = tiles[middles[edge][j]];
                switch (edge) {
                case 0: rects[size++] = {t, pos, 0}; break;
                case 1: rects[size++] = {t, side - t.w, pos}; break;
                case 2: rects[size++] = {t, pos, side - t.h}; break;
                case 3: rects[size++] = {t, 0, pos}; break;
                }
                pos += (edge % 2 == 0 ? t.w : t.h);
            }
        }
        for (int j = 0; j < size; ++j)
            for (int i = 0; i < j; ++i)
                if (overlap(rects[i], rects[j])) return;
        ++stats.nonoverlap[pattern];
        std::array<Bits, side> rows{};
        for (int i = 0; i < size; ++i) {
            const Rect r = rects[i];
            const Bits mask = ((Bits(1) << r.tile.w) - 1) << r.x;
            for (int j = r.y; j < r.y + r.tile.h; ++j) rows[j] |= mask;
        }
        if (fill(rows, available)) {
            ++stats.completions[pattern];
            std::cout << "Tilable subset";
            for (int j = 0; j < count; ++j) std::cout << ' ' << labels[j];
            std::cout << " | boundary";
            for (int j = 0; j < size; ++j) {
                const Rect r = rects[j];
                std::cout << ' ' << r.tile.k << ',' << r.x << ',' << r.y
                          << ',' << r.tile.w << ',' << r.tile.h;
            }
            std::cout << std::endl;
        }
    }

    template<class Process>
    void with_span(int required, int axis, int available, Process process) {
        for (int k : {required, required - 1}) {
            if (k < 1 || k > max_label) continue;
            int i = index[k];
            if (i < 0 || !(available & (1 << i))) continue;
            process(size_orientation(i, required, axis), available ^ (1 << i));
        }
    }

    Rect middle_rectangle(int edge, int position, const Tile& t) const {
        switch (edge) {
        case 0: return {t, position, 0};
        case 1: return {t, side - t.w, position};
        case 2: return {t, position, side - t.h};
        default: return {t, 0, position};
        }
    }

    bool edges_disjoint(int a, int b) const {
        // Opposite edges are more than two maximum oblong spans apart.
        // Checking already constructed adjacent edge middles prunes doomed extensions.
        const int starts[] = {tiles[corners[0]].w, tiles[corners[1]].h,
                              tiles[corners[3]].w, tiles[corners[0]].h};
        int p = starts[a];
        for (int i = 0; i < patterns[pattern][a]; ++i) {
            const int ti = middles[a][i];
            const Rect first = middle_rectangle(a, p, tiles[ti]);
            int q = starts[b];
            for (int j = 0; j < patterns[pattern][b]; ++j) {
                const int tj = middles[b][j];
                if (overlap(first, middle_rectangle(b, q, tiles[tj]))) return false;
                q += span(tj, b);
            }
            p += span(ti, a);
        }
        return true;
    }

    void put_middles(int edge, int n, int required, int available) {
        const int slots = patterns[pattern][edge];
        if (n < 0 || n >= 3 || n >= slots) throw std::logic_error("invalid boundary segment");
        if (n + 1 == slots) {
            with_span(required, edge % 2, available, [&](int middle, int rest) {
                middles[edge][n] = middle;
                if (count == 11 && edge > 0 && !edges_disjoint(edge - 1, edge)) return;
                if (count == 11 && edge == 3 && !edges_disjoint(3, 0)) return;
                if (edge == 3) evaluate(rest);
                else walk(edge + 1, rest);
            });
            return;
        }
        for (int remain = available; remain; remain &= remain - 1) {
            const int i = __builtin_ctz(remain);
            for (int rot = 0; rot < 2; ++rot) {
                const int t = 2 * i + rot;
                const int span_left = required - span(t, edge);
                if (span_left < 1 || span_left > (slots - n - 1) * (max_label + 1)) continue;
                middles[edge][n] = t;
                put_middles(edge, n + 1, span_left, available ^ (1 << i));
            }
        }
    }

    void walk(int edge, int available) {
        if (edge == 3) {
            const int bl = tiles[corners[0]].k, tl = tiles[corners[3]].k;
            // A single long left edge is fixed by reflection in the horizontal center line.
            if ((pattern == 1 || pattern == 2) && bl < tl) return;
            const int required = side - span(corners[3], 3) - span(corners[0], 3);
            put_middles(3, 0, required, available);
            return;
        }
        for (int remain = available; remain; remain &= remain - 1) {
            const int i = __builtin_ctz(remain);
            // Reflections preserving the pair of opposite long edges can move any corner to BL.
            if ((pattern == 0 || pattern == 4) && labels[i] > tiles[corners[0]].k) continue;
            // The two adjacent long edges meet at TL. Reflection about the TL-BR diagonal
            // preserves them as an unordered pair and interchanges BL and TR.
            if (pattern == 3 && edge == 1 && labels[i] > tiles[corners[0]].k) continue;
            for (int rot = 0; rot < 2; ++rot) {
                const int next = 2 * i + rot;
                const int required = side - span(corners[edge], edge) - span(next, edge);
                corners[edge + 1] = next;
                put_middles(edge, 0, required, available ^ (1 << i));
            }
        }
    }

    void board() {
        const auto ordinal = visited++;
        if (ordinal < subsequence_begin || ordinal >= subsequence_end) return;
        ++stats.areas;
        index.fill(-1);
        for (int i = 0; i < count; ++i) {
            const int k = labels[i];
            index[k] = i;
            tiles[2 * i] = {k, k, k + 1};
            tiles[2 * i + 1] = {k, k + 1, k};
        }
        const int pattern_count = count == 9 ? 1 : count == 10 ? 2 : 5;
        for (pattern = 0; pattern < pattern_count; ++pattern) {
            if (chosen_pattern >= 0 && chosen_pattern != pattern) continue;
            for (int i = 0; i < count; ++i) {
                const int available = ((1 << count) - 1) ^ (1 << i);
                // Only the four-identical-edge topology also permits transposition at BL.
                for (int rot = 0; rot < (pattern == 0 ? 1 : 2); ++rot) {
                    corners[0] = 2 * i + rot;
                    walk(0, available);
                }
            }
        }
    }

    void subsets(int k, int remaining, int total) {
        if (remaining == 0) {
            if (total == 0) board();
            return;
        }
        if (k < remaining || total < prefix[remaining] ||
            total > prefix[k] - prefix[k - remaining]) return;
        labels[count - remaining] = k;
        subsets(k - 1, remaining - 1, total - area(k));
        subsets(k - 1, remaining, total);
    }

public:
    Sweep(int n, std::uint64_t first, std::uint64_t last, int topology)
        : count(n), subsequence_begin(first), subsequence_end(last), chosen_pattern(topology) {
        for (int i = 1; i <= max_label; ++i) prefix[i] = prefix[i - 1] + area(i);
    }
    Counts run() {
        subsets(max_label, count, target);
        return stats;
    }
};

int main(int argc, char** argv) {
    // With no arguments, replay the original 9- and 10-piece certificate.
    // For a shard: ./check_boundary 11 START END [PATTERN], using half-open area-subset ordinals.
    if (argc != 1 && argc != 4 && argc != 5) return 2;
    const int first_count = argc == 1 ? 9 : std::stoi(argv[1]);
    const int last_count = argc == 1 ? 10 : first_count;
    const auto begin = argc == 1 ? 0ULL : std::stoull(argv[2]);
    const auto end = argc == 1 ? ~0ULL : std::stoull(argv[3]);
    const int topology = argc == 5 ? std::stoi(argv[4]) : -1;
    if (first_count < 9 || last_count > 11 || begin > end || topology < -1 || topology > 4) return 2;
    for (int count = first_count; count <= last_count; ++count) {
        const Counts stats = Sweep(count, begin, end, topology).run();
        std::cout << "pieces=" << count << " area_subsets=" << stats.areas << std::endl;
        const int patterns = count == 9 ? 1 : count == 10 ? 2 : 5;
        for (int i = 0; i < patterns; ++i) {
            if (topology >= 0 && i != topology) continue;
            std::cout << "boundary=" << (i == 0 ? 8 : i == 1 ? 9 : 10);
            if (count == 11) std::cout << " pattern=" << i;
            std::cout << " perimeter=" << stats.perimeter[i] << " nonoverlap="
                      << stats.nonoverlap[i] << " completions=" << stats.completions[i] << std::endl;
        }
    }
}
