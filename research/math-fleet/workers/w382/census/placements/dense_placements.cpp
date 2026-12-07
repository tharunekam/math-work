#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;

bool free_half(Word word) {
    for (unsigned d=1; 3*d<45; ++d) {
        if (word & (word>>d) & (word>>(2*d)) & (word>>(3*d))) return false;
    }
    return true;
}

void extend(const char* file, int population, std::map<Word,unsigned>& placements) {
    std::ifstream input(file);
    if (!input) throw std::runtime_error("could not open seed list");
    std::vector<Word> outside;
    for (Word x=0; x<(Word{1}<<12); ++x) {
        if (std::popcount(x)==21-population) outside.push_back(x);
    }
    Word seed;
    int seeds=0;
    while (input>>seed) {
        if (seed>=(Word{1}<<33) || std::popcount(seed)!=population || !free_half(seed))
            throw std::runtime_error("invalid 33-site seed");
        ++seeds;
        for (unsigned start=0; start<=12; ++start) {
            Word low=(Word{1}<<start)-1;
            for (Word x:outside) {
                Word board=(seed<<start) | (x&low) | ((x&~low)<<33);
                if (free_half(board)) placements[board] |= 1u<<start;
            }
        }
    }
    if (!input.eof() || seeds!=(population==18 ? 1070 : 6)) throw std::runtime_error("seed domain");
}

int main(int argc, char** argv) {
    if (argc!=3) throw std::runtime_error("expected the 18- and 19-point seed lists");
    std::map<Word,unsigned> placements;
    extend(argv[1],18,placements);
    extend(argv[2],19,placements);
    for (auto [w,p]:placements) std::cout<<w<<' '<<p<<'\n';
    if (!std::cout) throw std::runtime_error("error writing dense physical halves");
}
