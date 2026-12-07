#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <stdexcept>
#include <string>
#include <vector>

// Reconstruct every input rank from an actual four-term progression or a free support.
using Word = std::uint64_t;
using RankTable = std::array<unsigned char, 1U << 20>;
constexpr Word domain = (Word{1} << 33) - 1;

void build_ranks(RankTable& rank) {
    for (unsigned mask = 1; mask < rank.size(); ++mask) {
        rank[mask] = std::popcount(mask);
        for (unsigned d = 1; 3*d < 20; ++d) {
            unsigned starts = mask & (mask >> d) & (mask >> (2*d)) & (mask >> (3*d));
            if (!starts) continue;
            unsigned first = std::countr_zero(starts);
            unsigned char best = 0;
            for (unsigned i = 0; i < 4; ++i)
                best = std::max(best, rank[mask ^ (1U << (first + i*d))]);
            rank[mask] = best;
            break;
        }
    }
}

struct Enumeration {
    const RankTable& rank;
    std::vector<Word> eighteen, nineteen;
    void visit(Word selected, Word open) {
        Word possible = selected | open;
        if (rank[possible & 65535] + rank[possible >> 16] < 18) return;
        if (!open) {
            unsigned k = std::popcount(selected);
            if (k > 19) throw std::runtime_error("unexpected rank-20 support");
            if (k == 18) eighteen.push_back(selected);
            if (k == 19) nineteen.push_back(selected);
            return;
        }
        unsigned i = std::countr_zero(open);
        Word bit = Word{1} << i;
        open ^= bit;
        visit(selected, open);
        selected |= bit;
        // The other selected sites precede i. Future sites that would
        // complete a progression ending after i can already be excluded.
        for (unsigned d = 1; 2*d <= i && i+d < 33; ++d) {
            Word earlier = Word{1} << (i-d) | Word{1} << (i-2*d);
            if ((selected & earlier) == earlier) open &= ~(Word{1} << (i+d));
        }
        visit(selected, open);
    }
};

void save(std::vector<Word>& rows, const std::string& path) {
    std::sort(rows.begin(), rows.end());
    std::ofstream out(path);
    for (Word value : rows) out << value << '\n';
    out.close();
    if (!out) throw std::runtime_error("failed to save seed list");
}

int main(int argc, char** argv) {
    if (argc != 4) throw std::runtime_error("usage: rebuild_dense_inputs small.bin 18.tsv 19.tsv");
    RankTable ranks{};
    build_ranks(ranks);
    std::ofstream out(argv[1], std::ios::binary);
    out.write(reinterpret_cast<const char*>(ranks.data()), ranks.size());
    out.close();
    if (!out) throw std::runtime_error("failed to save rank table");
    Enumeration search{ranks, {}, {}};
    search.visit(0, domain);
    if (search.eighteen.size() != 1070 || search.nineteen.size() != 6)
        throw std::runtime_error("unexpected seed cardinalities");
    save(search.eighteen, argv[2]);
    save(search.nineteen, argv[3]);
}
