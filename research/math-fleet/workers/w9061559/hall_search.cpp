/*
 * Exact finite Hall search for Erdos 711(i).
 * Usage: hall_search n W, where the available positions are m+1,...,m+W.
 * W is one less than the length of the open interval in the Lean statement.
 * Build with c++ -std=c++20 -O3 hall_search.cpp -o hall_search.
 */
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>

using Mask = std::uint64_t;
using Residue = std::uint64_t;
constexpr int max_n = 40;
constexpr int max_width = 128;

struct Slots {
    std::array<Mask, 2> bits{};
    void add(int slot) { bits[(slot - 1) / 64] |= Mask(1) << ((slot - 1) % 64); }
    int size() const { return std::popcount(bits[0]) + std::popcount(bits[1]); }
    bool contains(int slot) const {
        return (bits[(slot - 1) / 64] >> ((slot - 1) % 64)) & 1;
    }
    Slots operator|(const Slots& other) const {
        return Slots{{bits[0] | other.bits[0], bits[1] | other.bits[1]}};
    }
};

struct Search {
    int n, width;
    std::array<Mask, max_n + 1> multiples{};
    std::array<std::array<Slots, max_n>, max_n + 1> positions{};
    std::uint64_t families = 0, nodes = 0;
    Residue witness_offset = 0;
    Mask witness_rows = 0;
    Slots witness_positions{};

    Search(int order, int slots) : n(order), width(slots) {
        for (int d = 1; d <= n; ++d) {
            for (int k = d; k <= n; k += d) multiples[d] |= Mask(1) << (k - 1);
            for (int j = 1; j <= width; ++j)
                positions[d][(d - j % d) % d].add(j);
        }
    }

    // The selected residues so far say exactly m = offset (mod period).
    // For a new modulus d its distinct phases occur at t = 0,...,d/gcd(d,period)-1.
    bool check_phases(Mask generators, Mask rows, Slots neighbors, Residue offset, Residue period) {
        ++nodes;
        const int needed = std::popcount(rows);
        if (neighbors.size() >= needed) return false;
        if (!generators) {
            witness_offset = offset;
            witness_rows = rows;
            witness_positions = neighbors;
            return true;
        }
        int chosen = 0, fewest = max_n + 1, extensions = 0;
        for (Mask rest = generators; rest; rest &= rest - 1) {
            int d = std::countr_zero(rest) + 1;
            int count = d / std::gcd<Residue>(period, d);
            int viable = 0;
            for (int t = 0; t < count; ++t) {
                const auto phase = (offset + t * period) % d;
                if ((neighbors | positions[d][phase]).size() < needed) ++viable;
            }
            if (viable == 0) return false;
            if (viable < fewest) {
                chosen = d;
                fewest = viable;
                extensions = count;
            }
        }
        const Mask remaining = generators ^ (Mask(1) << (chosen - 1));
        for (int t = 0; t < extensions; ++t) {
            const Residue next = offset + t * period;
            const Slots updated = neighbors | positions[chosen][next % chosen];
            if (updated.size() < needed &&
                check_phases(remaining, rows, updated, next, period * extensions)) return true;
        }
        return false;
    }

    // A deficient row set remains deficient upon adjoining its multiples <= n.
    // Such sets are uniquely specified by their divisibility-minimal generators.
    bool enumerate(int d, Mask generators, Mask rows) {
        while (d <= n && (rows & (Mask(1) << (d - 1)))) ++d;
        if (d > n) {
            if (!rows) return false;
            ++families;
            return check_phases(generators, rows, {}, 0, 1);
        }
        if (enumerate(d + 1, generators, rows)) return true;
        return enumerate(d + 1, generators | (Mask(1) << (d - 1)), rows | multiples[d]);
    }
};

void print_set(Mask mask) {
    std::cout << '[';
    bool first = true;
    while (mask) {
        if (!first) std::cout << ',';
        std::cout << std::countr_zero(mask) + 1;
        first = false;
        mask &= mask - 1;
    }
    std::cout << ']';
}

int main(int argc, char** argv) {
    if (argc != 3) { std::cerr << "usage: hall_search n W\n"; return 2; }
    const int n = std::stoi(argv[1]), width = std::stoi(argv[2]);
    if (n < 1 || n > max_n || width < 1 || width > max_width) {
        std::cerr << "expected 1 <= n <= 40 and 1 <= W <= 128\n"; return 2;
    }
    Search search(n, width);
    bool bad = search.enumerate(1, 0, 0);
    std::cout << "{\"n\":" << n << ",\"slots\":" << width << ",\"all_offsets_match\":"
              << (bad ? "false" : "true") << ",\"families_visited\":" << search.families
              << ",\"phase_nodes\":" << search.nodes;
    if (bad) {
        std::cout << ",\"offset\":" << search.witness_offset << ",\"rows\":";
        print_set(search.witness_rows);
        std::cout << ",\"neighbor_positions\":"; std::cout << '[';
        bool first = true;
        for (int j = 1; j <= width; ++j) {
            if (!search.witness_positions.contains(j)) continue;
            if (!first) std::cout << ',';
            std::cout << j;
            first = false;
        }
        std::cout << ']';
    }
    std::cout << "}\n";
}
