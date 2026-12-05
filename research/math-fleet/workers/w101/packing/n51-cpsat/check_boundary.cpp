// Independent exact replay of the 9- and 10-piece boundary-topology enumeration.
// Compile with g++ -O3 -std=c++17 and run the resulting executable.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>

constexpr int side = 126;
constexpr int max_label = 51;
constexpr int target = side * side / 2;
using Bits = unsigned __int128;
constexpr Bits full_row = (Bits(1) << side) - 1;

struct Tile { int k, w, h; };
struct Rect { Tile tile; int x, y; };
struct Counts {
    std::uint64_t areas = 0;
    std::array<std::uint64_t, 2> perimeter{}, nonoverlap{}, completions{};
};

class Sweep {
    int count;
    std::array<int, 52> prefix{};
    std::array<int, 10> labels{};
    std::array<Tile, 20> tiles{};
    std::array<int, 53> index{};
    std::array<int, 4> corners{};
    std::array<int, 3> middles{};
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

    void evaluate(int left_lower, int left_upper, int available) {
        const int two = left_upper >= 0;
        ++stats.perimeter[two];
        const Tile bl = tiles[corners[0]], br = tiles[corners[1]];
        const Tile tr = tiles[corners[2]], tl = tiles[corners[3]];
        const Tile bottom = tiles[middles[0]], right = tiles[middles[1]];
        const Tile top = tiles[middles[2]], lower = tiles[left_lower];
        std::array<Rect, 9> rects{{
            {bl, 0, 0}, {br, side - br.w, 0}, {tr, side - tr.w, side - tr.h},
            {tl, 0, side - tl.h}, {bottom, bl.w, 0}, {right, side - right.w, br.h},
            {top, tl.w, side - top.h}, {lower, 0, bl.h}, {}
        }};
        if (two) rects[8] = {tiles[left_upper], 0, bl.h + lower.h};
        const int size = 8 + two;
        for (int j = 0; j < size; ++j)
            for (int i = 0; i < j; ++i)
                if (overlap(rects[i], rects[j])) return;
        ++stats.nonoverlap[two];
        std::array<Bits, side> rows{};
        for (int i = 0; i < size; ++i) {
            const Rect r = rects[i];
            const Bits mask = ((Bits(1) << r.tile.w) - 1) << r.x;
            for (int j = r.y; j < r.y + r.tile.h; ++j) rows[j] |= mask;
        }
        if (fill(rows, available)) {
            ++stats.completions[two];
            std::cout << "Tilable subset";
            for (int j = 0; j < count; ++j) std::cout << ' ' << labels[j];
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

    void walk(int edge, int available, bool two) {
        if (edge == 3) {
            const Tile top = tiles[corners[3]], bottom = tiles[corners[0]];
            const int remaining_height = side - top.h - bottom.h;
            if (!two) {
                with_span(remaining_height, 1, available,
                          [&](int l, int rest) { evaluate(l, -1, rest); });
            } else if (bottom.k > top.k) {
                for (int rest = available; rest; rest &= rest - 1) {
                    const int i = __builtin_ctz(rest);
                    for (int rot = 0; rot < 2; ++rot) {
                        const int lower = 2 * i + rot;
                        with_span(remaining_height - tiles[lower].h, 1, available ^ (1 << i),
                                  [&](int upper, int tail) { evaluate(lower, upper, tail); });
                    }
                }
            }
            return;
        }
        for (int remaining = available; remaining; remaining &= remaining - 1) {
            const int i = __builtin_ctz(remaining);
            if (!two && labels[i] > tiles[corners[0]].k) continue;
            for (int rot = 0; rot < 2; ++rot) {
                const int next = 2 * i + rot;
                const int required = side - span(corners[edge], edge) - span(next, edge);
                corners[edge + 1] = next;
                with_span(required, edge % 2, available ^ (1 << i),
                          [&](int middle, int rest) {
                              middles[edge] = middle;
                              walk(edge + 1, rest, two);
                          });
            }
        }
    }

    void board() {
        ++stats.areas;
        index.fill(-1);
        for (int i = 0; i < count; ++i) {
            const int k = labels[i];
            index[k] = i;
            tiles[2 * i] = {k, k, k + 1};
            tiles[2 * i + 1] = {k, k + 1, k};
        }
        for (int i = 0; i < count; ++i) {
            const int available = ((1 << count) - 1) ^ (1 << i);
            corners[0] = 2 * i;
            walk(0, available, false);
            if (count == 10) {
                for (int rot = 0; rot < 2; ++rot) {
                    corners[0] = 2 * i + rot;
                    walk(0, available, true);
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
    explicit Sweep(int n) : count(n) {
        for (int i = 1; i <= max_label; ++i) prefix[i] = prefix[i - 1] + area(i);
    }
    Counts run() {
        subsets(max_label, count, target);
        return stats;
    }
};

int main() {
    for (int count : {9, 10}) {
        const Counts stats = Sweep(count).run();
        std::cout << "pieces=" << count << " area_subsets=" << stats.areas << std::endl;
        for (int two = 0; two <= count - 9; ++two) {
            std::cout << "boundary=" << 8 + two << " perimeter=" << stats.perimeter[two]
                      << " nonoverlap=" << stats.nonoverlap[two] << " completions="
                      << stats.completions[two] << std::endl;
        }
    }
}
