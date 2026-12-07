// Independent check of fixed 22-site borders. Each border tries every 23-bit tail.
#include "census.hpp"

unsigned crossFromStarts(Word left) {
    Word forced = 0;
    for (unsigned step = 1; step <= 22; ++step) {
        Word starts = left & (left >> step) & (left >> (2 * step));
        if (3 * step < 45) {
            forced |= starts >> (45 - 3 * step);
        } else {
            forced |= starts << (3 * step - 45);
        }
    }
    if (forced > full) throw std::runtime_error("contact outside the border");
    return unsigned(forced);
}

Word reverseWord(Word board) {
    Word result = 0;
    for (unsigned site = 0; site < 45; ++site)
        if (board & (Word(1) << site)) result |= Word(1) << (44 - site);
    return result;
}

bool freeHalf(Word bits) {
    for (unsigned step = 1; step < 15; ++step) {
        Word pairs = bits & (bits >> step);
        if (pairs & (pairs >> (2 * step))) return false;
    }
    return true;
}

struct Sample {
    Word physical = 0, compatible = 0, free = 0, fingerprint = 0;
    std::array<Word, 30> steps{};
};

int main(int argc, char** argv) {
    if (argc != 20) throw std::runtime_error("supply eight census chunks and three sample borders");
    std::array<unsigned, 3> borders{};
    std::array<std::vector<Word>, 3> lefts;
    for (unsigned i = 0; i < 3; ++i) borders[i] = std::stoul(argv[17+i]);
    scan(17, argv, [&](Word left) {
        unsigned forced = crossFromStarts(left);
        for (unsigned i = 0; i < 3; ++i)
            if (!(forced & borders[i])) lefts[i].push_back(left);
    });
    for (unsigned i = 0; i < 3; ++i) {
        Sample result;
        const unsigned border = borders[i];
        for (unsigned tail = 0; tail < (1u << 23); ++tail) {
            Word normal = border | (Word(tail) << 22);
            if (std::popcount(normal) != 20 || !freeHalf(normal)) continue;
            ++result.physical;
            Word right = reverseWord(normal);
            unsigned reverseBan = crossFromStarts(right);
            for (Word left : lefts[i]) {
                if (reverseWord(left) & reverseBan) continue;
                ++result.compatible;
                std::array<bool, 90> sites{};
                for (unsigned k = 0; k < 45; ++k) {
                    sites[k] = (left >> k) & 1;
                    sites[k+45] = (normal >> k) & 1;
                }
                bool found = false;
                for (unsigned d = 1; d <= 29 && !found; ++d) {
                    for (unsigned a = 0; a+3*d < 90; ++a) {
                        if (sites[a] && sites[a+d] && sites[a+2*d] && sites[a+3*d]) {
                            if (!(a+d < 45 && 45 <= a+2*d)) throw std::runtime_error("not two against two");
                            ++result.steps[d];
                            result.fingerprint += left + 97*right + 193*a + d;
                            found = true;
                            break;
                        }
                    }
                }
                if (!found) ++result.free;
            }
        }
        std::cout << border << ' ' << result.physical << ' ' << result.compatible << ' '
                  << result.free << ' ' << result.fingerprint;
        for (unsigned d = 1; d <= 29; ++d) std::cout << ' ' << result.steps[d];
        std::cout << '\n';
    }
}
