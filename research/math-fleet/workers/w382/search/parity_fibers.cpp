// Exact maximum number of odd indices for a specified progression-free even mask.
// Input: one 45-bit mask per line. Output: the maximum and an attaining odd mask.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Mask = std::uint64_t;
constexpr int width = 45;
constexpr Mask full = (Mask{1} << width) - 1;
constexpr Mask bit(int index) { return Mask{1} << index; }

struct PriorPair {
    Mask earlier;
    Mask forbidden;
};

struct MixedPair {
    Mask evens;
    int odd1;
    int odd2;
};

class Solver {
    std::array<std::uint8_t, 1 << 15> rank{};
    std::array<std::vector<PriorPair>, width> triples;
    std::array<Mask, width> neighbors{};
    std::vector<MixedPair> mixed;
    std::vector<std::array<std::vector<int>, 3>> partitions;

    bool can_reach(Mask available, int required) const {
        if (std::popcount(available) < required) return false;
        int contiguous = 0;
        for (int offset : {0, 15, 30})
            contiguous += rank[(available >> offset) & 32767];
        if (contiguous < required) return false;
        for (const auto &parts : partitions) {
            int total = 0;
            for (const auto &part : parts) {
                unsigned compressed = 0;
                for (unsigned i = 0; i < part.size(); ++i)
                    compressed |= static_cast<unsigned>(available >> part[i] & 1) << i;
                total += rank[compressed];
            }
            if (total < required) return false;
        }
        return true;
    }

    bool extend(Mask chosen, Mask available, int required) {
        ++visited;
        if (required == 0) { witness = chosen; return true; }
        if (!can_reach(available, required)) return false;
        while (std::popcount(available) >= required) {
            const int index = std::countr_zero(available);
            available &= available - 1;
            Mask child = available & ~neighbors[index];
            for (const auto &rule : triples[index])
                if ((chosen & rule.earlier) == rule.earlier) child &= ~rule.forbidden;
            if (extend(chosen | bit(index), child, required - 1)) return true;
        }
        return false;
    }

public:
    std::uint64_t visited = 0;
    Mask witness = 0;

    Solver() {
        for (unsigned m = 1; m < rank.size(); ++m) {
            unsigned edge = 0;
            for (unsigned d = 1; 3*d < 15 && !edge; ++d) {
                unsigned starts = m & (m >> d) & (m >> (2*d)) & (m >> (3*d));
                if (starts) {
                    unsigned a = starts & (0u - starts);
                    edge = a | (a << d) | (a << (2*d)) | (a << (3*d));
                }
            }
            if (edge == 0) rank[m] = std::popcount(m);
            else while (edge) {
                unsigned b = edge & (0u - edge);
                edge ^= b;
                rank[m] = std::max(rank[m], rank[m ^ b]);
            }
        }
        for (int d = 1; 3*d < width; ++d)
            for (int a = 0; a + 3*d < width; ++a)
                triples[a + 2*d].push_back({bit(a) | bit(a+d), bit(a+3*d)});
        for (int d = 1; 3*d < 2*width; d += 2)
            for (int a = 0; a+3*d < 2*width; ++a) {
                int ev = a % 2;
                int od = 1 - ev;
                mixed.push_back({bit((a+ev*d)/2) | bit((a+(ev+2)*d)/2),
                                 (a+od*d)/2, (a+(od+2)*d)/2});
            }
        std::array<std::vector<int>, 3> by_three;
        for (int i = 0; i < width; ++i) by_three[i%3].push_back(i);
        partitions.push_back(by_three);
    }

    int maximum(Mask evens) {
        if (evens > full) throw std::invalid_argument("mask exceeds 45 positions");
        for (int d = 1; 3*d < width; ++d)
            if (evens & (evens >> d) & (evens >> (2*d)) & (evens >> (3*d)))
                throw std::invalid_argument("even mask contains a progression");
        neighbors.fill(0);
        for (const auto &pair : mixed)
            if ((evens & pair.evens) == pair.evens) {
                neighbors[pair.odd1] |= bit(pair.odd2);
                neighbors[pair.odd2] |= bit(pair.odd1);
            }
        visited = 0;
        for (int k = 3*rank.back(); k >= 0; --k)
            if (extend(0, full, k)) return k;
        throw std::logic_error("empty set failed");
    }
};

int main() {
    Solver solver;
    Mask evens;
    while (std::cin >> evens) {
        int maximum = solver.maximum(evens);
        std::cout << evens << ' ' << maximum << ' ' << solver.witness << ' '
                  << solver.visited << '\n';
    }
    return std::cin.eof() ? 0 : 2;
}
