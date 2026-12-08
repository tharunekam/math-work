#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Board = unsigned __int128;
using Mask = std::uint64_t;
constexpr int half = 45;
constexpr Mask fullRight = (Mask{1} << half) - 1;
std::vector<Board> progressions;
std::array<std::vector<Board>, 90> incident;
std::array<int, 4096> capacity{};

bool isFree(Mask w, int width) {
    for (int d = 1; 3*d < width; ++d) {
        if (w & (w >> d) & (w >> (2*d)) & (w >> (3*d))) return false;
    }
    return true;
}

void initialize() {
    for (int d = 1; 3*d < 90; ++d) {
        for (int a = 0; a+3*d < 90; ++a) {
            Board edge = 0;
            for (int i = 0; i < 4; ++i) edge |= Board{1} << (a+i*d);
            progressions.push_back(edge);
            for (int i = 0; i < 4; ++i) incident[a+i*d].push_back(edge);
        }
    }
    for (unsigned w = 1; w < capacity.size(); ++w) {
        if (isFree(w,12)) capacity[w] = std::popcount(w);
        else for (unsigned t = w; t; t &= t-1)
            capacity[w] = std::max(capacity[w], capacity[w ^ (t & -t)]);
    }
}

int blocks(Mask remaining) {
    int result = 0;
    while (remaining) {
        result += capacity[remaining & 4095];
        remaining >>= 12;
    }
    return result;
}

Mask removeForced(Board occupied, Mask available, const std::vector<Board>& edges) {
    for (Board edge : edges) {
        Board missing = edge & ~occupied;
        if (missing && !(missing & (missing-1))) available &= ~static_cast<Mask>(missing >> half);
    }
    return available;
}

struct Search {
    int best = 0;
    Mask witness = 0;
    std::uint64_t nodes = 0;

    void visit(Board occupied, Mask available, int chosen) {
        ++nodes;
        if (chosen > best) {
            best = chosen;
            witness = static_cast<Mask>(occupied >> half);
        }
        if (chosen + blocks(available) <= best) return;
        int j = std::countr_zero(available);
        Mask rest = available & (available-1);
        Board extended = occupied | (Board{1} << (half+j));
        visit(extended, removeForced(extended,rest,incident[half+j]), chosen+1);
        visit(occupied, rest, chosen);
    }
};

int main() {
    initialize();
    std::vector<Mask> fronts;
    for (Mask f = 0; f < (Mask{1}<<22); ++f)
        if (std::popcount(f)==7 && isFree(f,22)) fronts.push_back(f);
    int suffixes = 0, lefts = 0;
    std::cout << "suffix\tleft_21\tmax_right\tright_witness\tsearch_nodes\n";
    for (Mask t = 0; t < (Mask{1}<<23); ++t) {
        if (std::popcount(t)!=14 || !isFree(t,23)) continue;
        Mask forced = t << 22;
        int count = 0;
        for (Mask front : fronts) if (isFree(forced|front,45)) ++count;
        Search search;
        search.visit(forced, removeForced(forced,fullRight,progressions), 0);
        Board example = forced | (Board{search.witness} << half);
        if (std::popcount(search.witness) != search.best) return 2;
        for (Board edge : progressions) if ((edge & example)==edge) return 3;
        std::cout << t << '\t' << count << '\t' << search.best << '\t'
                  << search.witness << '\t' << search.nodes << std::endl;
        if (search.best > 19) return 4;
        ++suffixes;
        lefts += count;
    }
    return suffixes==12 && lefts==3563 ? 0 : 5;
}
