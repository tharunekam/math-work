/*
 * Exact finite Hall search for Erdos 711(i).
 * Usage: hall_search n W, where the available positions are m+1,...,m+W.
 * W is one less than the length of the open interval in the Lean statement.
 * Build with c++ -std=c++20 -O3 hall_cached.cpp -o hall_search.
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
#include <vector>
#include <unordered_map>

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

struct Extension {
    unsigned next_period;
    int count;
    int stride;
};

struct PeriodTable {
    std::vector<Residue> values{1};
    std::vector<std::array<Extension, max_n + 1>> extensions;

    explicit PeriodTable(int n) {
        std::unordered_map<Residue, unsigned> index{{1, 0}};
        for (int d = 2; d <= n; ++d) {
            const unsigned previous = values.size();
            for (unsigned i = 0; i < previous; ++i) {
                const Residue next = std::lcm(values[i], static_cast<Residue>(d));
                if (index.emplace(next, values.size()).second) values.push_back(next);
            }
        }
        extensions.resize(values.size());
        for (unsigned i = 0; i < values.size(); ++i) {
            const Residue p = values[i];
            for (int d = 1; d <= n; ++d) {
                const int count = d / std::gcd<Residue>(p, d);
                extensions[i][d] = {index.at(p * count), count, static_cast<int>(p % d)};
            }
        }
    }
};

struct Search {
    int n, width;
    PeriodTable periods;
    int shard_index, shard_count;
    std::array<Mask, max_n + 1> multiples{};
    std::array<std::array<Slots, max_n>, max_n + 1> positions{};
    std::uint64_t families = 0, nodes = 0;
    Residue witness_offset = 0;
    Mask witness_rows = 0;
    Slots witness_positions{};

    Search(int order, int slots, int index, int count)
        : n(order), width(slots), periods(order), shard_index(index), shard_count(count) {
        for (int d = 1; d <= n; ++d) {
            for (int k = d; k <= n; k += d) multiples[d] |= Mask(1) << (k - 1);
            for (int j = 1; j <= width; ++j)
                positions[d][(d - j % d) % d].add(j);
        }
    }

    // The selected residues so far say exactly m = offset (mod period).
    // For a new modulus d its distinct phases occur at t = 0,...,d/gcd(d,period)-1.
    bool check_phases(Mask generators, Mask rows, Slots neighbors, Residue offset, unsigned period_index) {
        const Residue period = periods.values[period_index];
        const auto& options = periods.extensions[period_index];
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
            int count = options[d].count;
            int viable = 0;
            const int stride = options[d].stride;
            int phase = offset % d;
            for (int t = 0; t < count && viable < fewest; ++t) {
                if ((neighbors | positions[d][phase]).size() < needed) ++viable;
                phase += stride;
                if (phase >= d) phase -= d;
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
                check_phases(remaining, rows, updated, next, options[chosen].next_period)) return true;
        }
        return false;
    }

    // A deficient row set remains deficient upon adjoining its multiples <= n.
    // Such sets are uniquely specified by their divisibility-minimal generators.
    bool enumerate(int d, Mask generators, Mask rows) {
        while (d <= n && (rows & (Mask(1) << (d - 1)))) ++d;
        if (d > n) {
            if (!rows) return false;
            // The fixed integer hash partitions the row masks into disjoint shards.
            // With one shard every nonempty upward-closed family is visited.
            if (shard_count > 1) {
                Mask key = rows;
                key = (key ^ (key >> 30)) * 0xbf58476d1ce4e5b9ULL;
                key = (key ^ (key >> 27)) * 0x94d049bb133111ebULL;
                key ^= key >> 31;
                if (key % static_cast<unsigned>(shard_count) != static_cast<unsigned>(shard_index))
                    return false;
            }
            ++families;
            // A single small divisor or the path of consecutive max_d-slot
            // blocks can certify the entire row set before enumerating phases.
            int size = std::popcount(rows);
            int min_d = std::countr_zero(generators) + 1;
            int max_d = 64 - std::countl_zero(rows);
            if (width / min_d >= size) return false;
            int blocks = width / max_d;
            if (blocks >= 2) {
                // The smallest feasible alternating block sum is
                // min_x ceil(blocks/2)*x + floor(blocks/2)*ceil(size/x).
                // See ../block-bound-and-n30.md for the path averaging proof.
                bool possible = false;
                for (int x = 1; x <= size; ++x) {
                    int y = (size + x - 1) / x;
                    if (((blocks + 1) / 2) * x + (blocks / 2) * y < size) {
                        possible = true;
                        break;
                    }
                }
                if (!possible) return false;
            }
            return check_phases(generators, rows, {}, 0, 0);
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
    if (argc != 3 && argc != 5) {
        std::cerr << "usage: hall_search n W [shard_index shard_count]\n";
        return 2;
    }
    const int n = std::stoi(argv[1]), width = std::stoi(argv[2]);
    if (n < 1 || n > max_n || width < 1 || width > max_width) {
        std::cerr << "expected 1 <= n <= 40 and 1 <= W <= 128\n"; return 2;
    }
    const int index = argc == 5 ? std::stoi(argv[3]) : 0;
    const int count = argc == 5 ? std::stoi(argv[4]) : 1;
    if (index < 0 || count <= index) { std::cerr << "invalid shard index or count\n"; return 2; }
    Search search(n, width, index, count);
    bool bad = search.enumerate(1, 0, 0);
    std::cout << "{\"n\":" << n << ",\"slots\":" << width;
    if (count > 1)
        std::cout << ",\"shard_index\":" << index << ",\"shard_count\":" << count
                  << ",\"shard_without_obstruction\":";
    else
        std::cout << ",\"all_offsets_match\":";
    std::cout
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
