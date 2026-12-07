#include "frontier_search.hpp"

using Board = unsigned __int128;
struct LeftWord {
    Word word;
    unsigned near;
    int next;
};

struct FacingWord {
    Word word;
    unsigned near;
};

class Join {
    std::vector<int> headByBan;
    std::vector<LeftWord> catalogue;
    std::vector<FacingWord> forward;
    unsigned previousFront = full + 1;

    void selectPartners(unsigned border, unsigned expected) {
        // Every free 23-site tail has at most 14 sites, so a 20-point
        // word uses at least six border sites. Also check this on each
        // actual border before relying on the smaller catalogue.
        if (std::popcount(border) < 6) throw std::runtime_error("20-point word with fewer than six border sites");
        forward.clear();
        const unsigned allowed = full ^ border;
        unsigned subset = allowed;
        for (;;) {
            for (int index = headByBan[subset]; index != -1; index = catalogue[index].next) {
                const LeftWord& left = catalogue[index];
                forward.push_back({left.word, left.near});
            }
            if (subset == 0) break;
            subset = (subset - 1) & allowed;
        }
        if (forward.size() != expected) throw std::runtime_error("forward domain mismatch");
        previousFront = border;
    }

public:
    Word comparisons = 0, coupled = 0, free = 0, fingerprint = 0;
    std::array<Word,30> steps{};

    explicit Join(unsigned maxRows) : headByBan(full + 1, -1) {
        catalogue.reserve(maxRows);
    }

    void index(Word word, unsigned ban, unsigned near, unsigned mandatory) {
        if ((ban & mandatory) || std::popcount(full ^ ban) < 6) return;
        catalogue.push_back({word, near, headByBan[ban]});
        headByBan[ban] = int(catalogue.size() - 1);
    }

    void consider(unsigned border, Word right, unsigned expected, unsigned reverseBan) {
        if (border != previousFront) selectPartners(border, expected);
        const Board upper = Board(reverse45(right)) << 45;
        comparisons += forward.size();
        for (const FacingWord& left : forward) {
            if (left.near & reverseBan) continue;
            ++coupled;
            Board board = upper | left.word;
            bool witnessed = false;
            for (unsigned step = 1; step <= 29; ++step) {
                Board starts = board & (board >> step) & (board >> (2*step)) & (board >> (3*step));
                if (!starts) continue;
                Word low = Word(starts);
                unsigned start = low ? std::countr_zero(low) : 64 + std::countr_zero(Word(starts >> 64));
                if (start + step >= 45 || start + 2*step < 45 || start + 3*step >= 90)
                    throw std::runtime_error("reciprocal pair has a non-central progression");
                ++steps[step];
                fingerprint += left.word + 97*right + 193*start + step;
                witnessed = true;
                break;
            }
            if (!witnessed) {
                if (!free) std::cerr << "free 41-point pair: " << left.word << ' ' << right << '\n';
                ++free;
            }
        }
    }
};

int main(int argc, char** argv) {
    if (argc != 21) throw std::runtime_error("supply eight chunks and two half-open ranges: borders and left rows");
    unsigned low = std::stoul(argv[17]), high = std::stoul(argv[18]);
    unsigned firstLeft = std::stoul(argv[19]), endLeft = std::stoul(argv[20]);
    if (low >= high || high > full + 1 || firstLeft >= endLeft || endLeft > 8281508)
        throw std::runtime_error("invalid border or row range");
    const unsigned changing = std::bit_width(low ^ (high - 1));
    const unsigned mandatory = low & ~((1u << changing) - 1);
    Run search;
    Join join(endLeft - firstLeft);
    unsigned ordinal = 0;
    scan(17, argv, [&](Word word) {
        unsigned row = ordinal++;
        if (row < firstLeft || row >= endLeft) return;
        unsigned ban = banned(word), near = front(word);
        ++search.prefixBans[ban];
        ++search.prefixFaces[near];
        join.index(word, ban, near, mandatory);
    });
    down(search.prefixBans);
    down(search.prefixFaces);
    search.joint = [&](unsigned border, Word word, unsigned expected, unsigned ban) {
        join.consider(border, word, expected, ban);
    };
    for (unsigned border = low; border < high; ++border) search.calculate(border);
    Word witnessed = 0;
    for (Word amount : join.steps) witnessed += amount;
    if (witnessed + join.free != join.coupled || join.coupled > search.reciprocalUpper)
        throw std::runtime_error("inconsistent pair totals");
    std::cout << low << ' ' << high << ' ' << firstLeft << ' ' << endLeft << ' ' << search.forwardPairs
              << ' ' << join.coupled << ' ' << join.free << ' ' << join.fingerprint << '\n';
    for (unsigned d = 1; d <= 29; ++d) std::cout << (d == 1 ? "" : " ") << join.steps[d];
    std::cout << '\n';
    return join.free ? 1 : 0;
}
