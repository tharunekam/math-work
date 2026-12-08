#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <unordered_set>
#include <vector>

using Mask = std::uint32_t;
using Key = std::uint64_t;
using State = std::vector<Key>;
using FourStates = std::array<State, 4>;
using Tile = std::array<Mask, 3>;

constexpr int depth = 15;
constexpr int bits = depth + 2;
constexpr Mask mandatory = (Mask{1} << depth) - 1;
constexpr Mask all = (Mask{1} << bits) - 1;

Key pack(Mask a, Mask b) { return (Key{a} << bits) | b; }
Mask first(Key v) { return v >> bits; }
Mask second(Key v) { return v & all; }

struct Column {
    std::array<std::vector<Tile>, depth> at;
    std::vector<Tile> optional;

    Column() {
        for (int y = 0; y < depth; ++y) {
            for (int row : {y, y + 2}) {
                for (int end : {0, 2}) {
                    Mask horizontal = Mask{1} << row;
                    Tile tile = {horizontal, horizontal, horizontal};
                    tile[end] = Mask{7} << y;
                    if (!(tile[0] & mandatory)) optional.push_back(tile);
                    for (int j = 0; j < depth; ++j)
                        if (tile[0] & (Mask{1} << j)) at[j].push_back(tile);
                }
            }
        }
    }

    void finish(size_t i, Mask l, Mask m, Mask r, std::unordered_set<Key>& out) const {
        if (i == optional.size()) { out.insert(pack(m, r)); return; }
        finish(i + 1, l, m, r, out);
        const auto &v = optional[i];
        if (!(l & v[0]) && !(m & v[1]) && !(r & v[2]))
            finish(i + 1, l | v[0], m | v[1], r | v[2], out);
    }

    void fill(Mask l, Mask m, Mask r, std::unordered_set<Key>& out) const {
        Mask needed = mandatory & ~l;
        if (!needed) { finish(0, l, m, r, out); return; }
        for (const auto &v : at[std::countr_zero(needed)])
            if (!(l & v[0]) && !(m & v[1]) && !(r & v[2]))
                fill(l | v[0], m | v[1], r | v[2], out);
    }

    State next(const State& input, Mask holes) const {
        std::unordered_set<Key> result;
        for (auto v : input)
            if (!(first(v) & holes)) fill(first(v) | holes, second(v), 0, result);
        State sorted(result.begin(), result.end());
        std::sort(sorted.begin(), sorted.end());
        return sorted;
    }
};

using Point = std::array<int, 2>;
using Pair = std::array<Point, 2>;
constexpr std::array<Pair, 4> patterns{{
    Pair{Point{0,0},Point{0,2}}, Pair{Point{0,0},Point{2,0}},
    Pair{Point{0,3},Point{3,2}}, Pair{Point{3,0},Point{2,3}}
}};

State prefix(const Column& column, const Pair& pattern, int width) {
    State s{0};
    for (int x = 0; x < width; ++x) {
        Mask holes = 0;
        for (auto p : pattern) if (p[0] == x) holes |= Mask{1} << p[1];
        s = column.next(s, holes);
    }
    return s;
}

// Two unprocessed columns separate the finished left and right halves.
// A V spans three columns. Every V crossing the gap is already selected
// in exactly one half. Opposite protrusions must partition every required
// gap cell, and must be disjoint on both optional buffer rows as well.
bool join(const State& left, const std::unordered_set<Key>& right) {
    for (Key v : left) {
        Mask a = first(v), b = second(v);
        Mask rightFirst = mandatory & ~b, rightSecond = mandatory & ~a;
        for (Mask i = 0; i != 4; ++i) for (Mask j = 0; j != 4; ++j) {
            Mask rb = rightFirst | (i << depth), ra = rightSecond | (j << depth);
            if (!(b & rb) && !(a & ra) && right.contains(pack(rb, ra))) return true;
        }
    }
    return false;
}

int main() {
    const Column column;
    FourStates left;
    std::array<std::unordered_set<Key>,4> right;
    for (int i = 0; i < 4; ++i) {
        left[i] = prefix(column,patterns[i],15);
        auto terminal = prefix(column,patterns[i],13);
        right[i].insert(terminal.begin(),terminal.end());
    }
    FourStates at55;
    for (int n = 30; n <= 61; ++n) {
        if (n == 55) at55 = left;
        if (n == 61) {
            if (left != at55) throw std::logic_error("frontiers at 55 and 61 differ");
            std::cout << "cycle 55 61\n"; break;
        }
        std::array<bool,4> possible{};
        std::cout << n;
        for (int i = 0; i < 4; ++i) {
            unsigned row = 0;
            for (int j = 0; j < 4; ++j) {
                if (join(left[i],right[j])) { row |= 1u << j; possible[i] = true; }
            }
            std::cout << ' ' << row;
        }
        std::cout << '\n' << std::flush;
        for (int i = 0; i < 4; ++i)
            if (possible[i] && possible[i ^ 1]) throw std::logic_error("joint corner reached");
        for (auto& l : left) l = column.next(l,0);
    }
}
