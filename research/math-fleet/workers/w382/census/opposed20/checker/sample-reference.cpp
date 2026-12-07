// Independent check of fixed 22-site borders. Each border tries every 23-bit tail.
#include "../balanced/checked/census.hpp"

struct Counts {
    Word physical = 0;
    Word reversePossible = 0;
    Word forwardPairs = 0;
    Word upper = 0;
    Word sum = 0;
};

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

int main(int argc, char** argv) {
    if (argc < 18) throw std::runtime_error("supply census chunks and at least one 22-bit border");
    std::vector<unsigned> borders, allowed;
    for (int i = 17; i < argc; ++i) {
        unsigned id = std::stoul(argv[i]);
        if (id > full) throw std::runtime_error("invalid border");
        borders.push_back(id);
        allowed.push_back(0);
    }

    std::vector<unsigned> faceFrequency(full + 1);
    scan(17, argv, [&](Word left) {
        const unsigned ban = crossFromStarts(left);
        for (unsigned index = 0; index < borders.size(); ++index)
            if (!(ban & borders[index])) ++allowed[index];
        ++faceFrequency[reverseWord(left) & full];
    });

    // Cache exact counts obtained by listing submasks of each permitted border.
    std::vector<int> cachedFaces(full + 1, -1);
    const auto compatibleFaces = [&](unsigned allowedFace) {
        int& saved = cachedFaces[allowedFace];
        if (saved >= 0) return unsigned(saved);
        unsigned total = 0, subset = allowedFace;
        for (;;) {
            total += faceFrequency[subset];
            if (subset == 0) break;
            subset = (subset - 1) & allowedFace;
        }
        saved = int(total);
        return total;
    };

    for (unsigned index = 0; index < borders.size(); ++index) {
        unsigned border = borders[index], mates = allowed[index];
        Counts counts;
        if (mates) {
            for (unsigned tail = 0; tail < (1u << 23); ++tail) {
                Word bits = border | (Word(tail) << 22);
                if (std::popcount(bits) != 20 || !freeHalf(bits)) continue;
                const Word word = reverseWord(bits);
                ++counts.physical;
                counts.sum += word;
                counts.forwardPairs += mates;
                unsigned reverse = compatibleFaces(full ^ crossFromStarts(word));
                if (reverse) ++counts.reversePossible;
                counts.upper += std::min(mates, reverse);
            }
        }
        std::cout << border << ' ' << counts.physical << ' ' << counts.reversePossible
                  << ' ' << counts.forwardPairs << ' ' << counts.upper << ' ' << counts.sum << '\n';
    }
}
