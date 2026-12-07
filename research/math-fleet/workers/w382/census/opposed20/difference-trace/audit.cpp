#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <tuple>
#include <vector>

using Word = std::uint64_t;
using Board = unsigned __int128;
using Menu = std::uint32_t;
using Pair = std::pair<Word, Word>;
constexpr Word expectedRows = 2892294;
using Bytes = std::array<unsigned char, 16>;

Word readWord(const unsigned char* bytes) {
    Word result = 0;
    for (unsigned i = 0; i < 8; ++i) result |= Word(bytes[i]) << (8*i);
    return result;
}

void writePair(std::ostream& stream, Pair row) {
    Bytes bytes{};
    for (unsigned i = 0; i < 8; ++i) {
        bytes[i] = (row.first >> (8*i)) & 255;
        bytes[i+8] = (row.second >> (8*i)) & 255;
    }
    stream.write(reinterpret_cast<const char*>(bytes.data()), bytes.size());
}

Word reflect45(Word inward) {
    Word physical = 0;
    for (unsigned i = 0; i < 45; ++i) physical |= ((inward >> i) & 1) << (44-i);
    return physical;
}

struct Observation {
    Word count = 0;
    Pair first{};
};

struct Geometry {
    std::array<Board,30> crossing{};
    std::array<Word,30> firstCounts{};
    Word fingerprint = 0;

    Geometry() {
        for (unsigned d = 1; d < 30; ++d)
            for (unsigned a = 0; a+3*d < 90; ++a)
                if (a+d < 45 && 45 <= a+2*d) crossing[d] |= Board(1) << a;
    }

    Menu inspect(Pair p) {
        const auto [left, right] = p;
        if ((left >> 45) || (right >> 45) || std::popcount(left) != 21 || std::popcount(right) != 20)
            throw std::runtime_error("invalid physical half");
        const Board w = Board(left) | (Board(reflect45(right)) << 45);
        Menu result = 0;
        for (unsigned d = 1; d < 30; ++d) {
            const Board starts = w & (w>>d) & (w>>(2*d)) & (w>>(3*d));
            if (!starts) continue;
            if (starts & ~crossing[d]) throw std::runtime_error("non-central progression");
            if (!result) {
                // Every two-plus-two start is in the left half.
                const unsigned a = std::countr_zero(static_cast<Word>(starts));
                ++firstCounts[d];
                fingerprint += left + 97*right + 193*a + d;
            }
            result |= 1U << (d-1);
        }
        if (!result) throw std::runtime_error("progression-free 41-point board");
        return result;
    }
};

const std::array<Word,30> original = {0,144193,133276,198232,290978,169217,218167,
    226690,274417,353059,288930,150162,61152,55733,56896,38550,61183,43133,19340,54837,
    31166,13537,5801,2174,1325,118,20,7,1,0};

int main() {
    const char* raw = "join-order.bin";
    if (std::filesystem::file_size(raw) != 16*expectedRows)
        throw std::runtime_error("unexpected raw trace size");
    std::ifstream input(raw,std::ios::binary);
    input.exceptions(std::ios::badbit | std::ios::failbit);
    std::vector<Pair> pairs;
    pairs.reserve(expectedRows);
    for (Word i=0; i<expectedRows; ++i) {
        Bytes bytes{};
        input.read(reinterpret_cast<char*>(bytes.data()), bytes.size());
        pairs.emplace_back(readWord(bytes.data()), readWord(bytes.data()+8));
    }
    std::sort(pairs.begin(), pairs.end());
    if (std::adjacent_find(pairs.begin(),pairs.end()) != pairs.end())
        throw std::runtime_error("duplicate physical pair");
    std::ofstream stable("opposed-21-20.uint64le",std::ios::binary);
    stable.exceptions(std::ios::badbit | std::ios::failbit);

    std::map<Menu,Observation> menus;
    Geometry geo;
    for (const Pair& p : pairs) {
        writePair(stable,p);
        auto& observed = menus[geo.inspect(p)];
        if (observed.count == 0) observed.first = p;
        ++observed.count;
    }
    stable.close();
    if (geo.firstCounts != original || geo.fingerprint != 18315422863504416149ULL)
        throw std::runtime_error("original full-join totals disagree");

    std::ofstream table("menus.tsv");
    table.exceptions(std::ios::badbit | std::ios::failbit);
    std::vector<Menu> ordered;
    for (const auto& [mask, record] : menus) {
        table << mask << '\t' << record.count << '\t' << record.first.first << '\t' << record.first.second << '\n';
        ordered.push_back(mask);
    }
    table.close();
    std::sort(ordered.begin(),ordered.end(),[](Menu a, Menu b) {
        return std::tuple{std::popcount(a),a}<std::tuple{std::popcount(b),b};
    });
    std::ofstream witnesses("minimal.tsv");
    witnesses.exceptions(std::ios::badbit | std::ios::failbit);
    std::vector<Menu> minima;
    Menu forced=0;
    for (Menu m : ordered) {
        const bool redundant = std::any_of(minima.begin(),minima.end(),[m](Menu r){return (m&r)==r;});
        if (redundant) continue;
        minima.push_back(m);
        if (std::has_single_bit(m)) forced |= m;
        const Observation& o=menus.at(m);
        witnesses << m << '\t' << o.count << '\t' << o.first.first << '\t' << o.first.second << '\n';
    }
    witnesses.close();

    constexpr Menu knownForced = (1U<<4)|(1U<<18)|(1U<<19)|(1U<<22)|(1U<<23)|(1U<<24);
    if ((forced & knownForced) != knownForced) throw std::runtime_error("missing established singleton");
    std::vector<Menu> optional;
    for (unsigned i=0;i<29;++i) if (!(forced & (1U<<i))) optional.push_back(1U<<i);
    const Menu states=1U<<optional.size();
    std::vector<unsigned char> bad(states,0);
    for (Menu m : minima) if (!(m&forced)) {
        Menu compact=0;
        for (std::size_t i=0;i<optional.size();++i) if (m&optional[i]) compact |= 1U<<i;
        bad[compact]=1;
    }
    // bad[X] iff X contains every member of some required menu.
    for (Menu bit=1;bit<states;bit<<=1)
        for (Menu off=0;off<states;off+=2*bit)
            for (Menu i=0;i<bit;++i) bad[off+bit+i] |= bad[off+i];
    unsigned best=30;
    std::vector<Menu> winners;
    for (Menu s=0;s<states;++s) if (!bad[(states-1)^s]) {
        const unsigned size=std::popcount(forced)+std::popcount(s);
        if (size>best) continue;
        if (size<best) {best=size; winners.clear();}
        Menu full=forced;
        for (std::size_t i=0;i<optional.size();++i) if (s&(1U<<i)) full |= optional[i];
        winners.push_back(full);
    }
    std::sort(winners.begin(),winners.end());
    std::ofstream opt("optimal.tsv");
    opt.exceptions(std::ios::badbit | std::ios::failbit);
    for (Menu m:winners) opt << m << '\n';
    opt.close();
    std::cout << pairs.size() << ' ' << menus.size() << ' ' << minima.size() << ' ' << forced << ' '
              << states << ' ' << best << ' ' << winners.size() << ' ' << geo.fingerprint << '\n';
}
