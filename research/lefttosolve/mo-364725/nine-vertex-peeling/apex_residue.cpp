// Enumerate connected simplex families on eight vertices whose shared ridges
// support full binary column rank. A mask represents a simplex.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string_view>
#include <vector>

using Bits = unsigned __int128;

struct Blocked {
    std::array<std::uint64_t,2> masks{};
    bool contains(int tetra) const { return (masks[tetra/64] >> (tetra%64)) & 1; }
    void insert(int tetra) { masks[tetra/64] |= std::uint64_t(1) << (tetra%64); }
};

int count_bits(Bits b) { return __builtin_popcountll(static_cast<std::uint64_t>(b)) + __builtin_popcountll(static_cast<std::uint64_t>(b >> 64)); }
int first_bit(Bits b) { auto low=static_cast<std::uint64_t>(b); return low ? __builtin_ctzll(low) : 64+__builtin_ctzll(static_cast<std::uint64_t>(b>>64)); }
int last_bit(Bits b) { auto high=static_cast<std::uint64_t>(b>>64); return high ? 127-__builtin_clzll(high) : 63-__builtin_clzll(static_cast<std::uint64_t>(b)); }

class Families {
    static constexpr int vertices = 8;
    const int facets, exposed_limit, exposed_floor, cell_vertices;
    const bool rank_cut;
    std::vector<int> tops, triangles, active;
    std::array<std::vector<int>,70> cofaces{};
    std::array<Bits,70> boundary{};
    std::uint64_t visits = 0, emitted = 0;

    bool independent(Bits removed) const {
        std::array<Bits,70> pivots{};
        for (int t : active) {
            Bits vector = boundary[t] & ~removed;
            while (vector) {
                int row = last_bit(vector);
                if (!pivots[row]) { pivots[row] = vector; break; }
                vector ^= pivots[row];
            }
            if (!vector) return false;
        }
        return true;
    }

    void search(int used, Bits once, Bits shared, Bits marked, Blocked blocked) {
        ++visits;
        int left = facets - static_cast<int>(active.size());
        if (count_bits(once) > exposed_limit + cell_vertices*left) return;
        // Every added simplex can promote at most cell_vertices singleton ridges to shared.
        if (rank_cut && count_bits(shared) + cell_vertices*left < facets + 10) return;
        if (!left) {
            if (count_bits(once) >= exposed_floor && count_bits(once) <= exposed_limit && independent(once)) {
                ++emitted;
                for (int t : active) std::cout << tops[t] << ' ';
                std::cout << '\n';
            }
            return;
        }
        // A new coface meeting an old triangle has at most one new vertex.
        int bound = 1 << std::min(vertices, used + 1);
        auto extend = [&](int t, Blocked excluded) {
            excluded.insert(t);
            Bits rows = boundary[t];
            active.push_back(t);
            if (independent(marked)) {
                int next_used = std::max(used, 32 - __builtin_clz(tops[t]));
                Bits next_once = (once & ~rows) | (rows & ~(once | shared));
                search(next_used, next_once, shared | (rows & once), marked, excluded);
            }
            active.pop_back();
        };
        Bits pending = once & ~marked;
        if (!pending) {
            // A connected proper extension must touch a shared triangle:
            // the other old triangles are marked as finally exposed.
            for (int t=0; t<static_cast<int>(tops.size()); ++t) {
                if (tops[t] < bound && !blocked.contains(t) && (boundary[t] & shared)) {
                    extend(t, blocked);
                    blocked.insert(t);
                }
            }
            return;
        }
        int chosen = -1;
        std::vector<int> shortest;
        while (pending) {
            int r = first_bit(pending);
            pending &= pending - 1;
            std::vector<int> candidates;
            for (int t : cofaces[r])
                if (tops[t] < bound && !blocked.contains(t)) candidates.push_back(t);
            if (chosen < 0 || candidates.size() < shortest.size()) {
                chosen = r;
                shortest = std::move(candidates);
            }
        }
        if (count_bits(marked) < exposed_limit) {
            Blocked exclude_cofaces = blocked;
            for (int t : cofaces[chosen]) exclude_cofaces.insert(t);
            Bits new_marked = marked | (Bits(1) << chosen);
            if (independent(new_marked))
                search(used, once, shared, new_marked, exclude_cofaces);
        }
        for (int t : shortest) {
            extend(t, blocked);
            blocked.insert(t);
        }
    }
public:
    Families(int count, int limit, int floor, int k, bool filter_rank) : facets(count), exposed_limit(limit), exposed_floor(floor), cell_vertices(k), rank_cut(filter_rank) {
        for (int mask=0; mask<(1<<vertices); ++mask) {
            if (__builtin_popcount(static_cast<unsigned>(mask)) == cell_vertices) tops.push_back(mask);
            if (__builtin_popcount(static_cast<unsigned>(mask)) == cell_vertices-1) triangles.push_back(mask);
        }
        for (int t=0; t<static_cast<int>(tops.size()); ++t)
            for (int r=0; r<static_cast<int>(triangles.size()); ++r)
                if ((tops[t] & triangles[r]) == triangles[r]) {
                    boundary[t] |= Bits(1) << r;
                    cofaces[r].push_back(t);
                }
    }
    void run() {
        active.push_back(0);
        Blocked initial;
        initial.insert(0);
        search(cell_vertices, boundary[0], 0, 0, initial);
        std::cerr << "visits=" << visits << " presentations=" << emitted << '\n';
    }
};

int main(int argc, char** argv) {
    int k = 4;
    bool rank_cut = false;
    while (argc >= 2 && std::string_view(argv[1]).substr(0, 2) == "--") {
        std::string_view flag(argv[1]);
        if (flag == "--five-vertex-cells") k = 5;
        else if (flag == "--rank-cutoff") rank_cut = true;
        else return 2;
        --argc;
        ++argv;
    }
    if (argc < 2 || argc > 4) return 2;
    int count = argc == 2 ? 10 : std::atoi(argv[1]);
    int upper = std::atoi(argv[argc == 2 ? 1 : 2]);
    int lower = argc == 4 ? std::atoi(argv[3]) : 0;
    if (count < 1 || count > 18 || lower < 0 || lower > upper || upper > k*count) return 2;
    Families(count, upper, lower, k, rank_cut).run();
}
