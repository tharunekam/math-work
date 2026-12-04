#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <set>
#include <string>
#include <tuple>
#include <unordered_map>
#include <unordered_set>
#include <vector>

using Word = std::uint32_t;
using Wide = std::uint64_t;
constexpr unsigned core = 17;
constexpr unsigned span = 19;
constexpr Word mask = (Word{1} << span) - 1;

struct Tile {
    Word top, middle, bottom;
    int horizontal, vertical;
};

constexpr std::array<Tile,5> choices {{
    {0,0,0,-1,-1},
    {7,1,1,0,0}, {7,4,4,0,2},
    {1,1,7,2,0}, {4,4,7,2,2}
}};

struct Move {
    Wide state, shared;
    unsigned south;
    auto operator<=>(const Move&) const = default;
};

struct Signature {
    Word east, south;
    Wide shared;
    auto operator<=>(const Signature&) const = default;
};

std::vector<Move> moves(unsigned column, Word target, Wide input) {
    const Word u = input & mask, v = input >> span;
    std::vector<Move> out;
    auto scan = [&](auto&& self, unsigned r, Word incoming, Word following,
                    Word first, Word second, unsigned south, Wide shared) -> void {
        if (r == span) {
            assert(incoming == 0 && following == 0);
            out.push_back({first | (Wide(second) << span), shared, south});
            return;
        }
        for (const auto& tile : choices) {
            Wide nextShared = shared;
            if (tile.horizontal >= 0) {
                if (r >= core) continue;
                const unsigned armRow = r + tile.horizontal;
                const unsigned armCol = column + tile.vertical;
                if (armRow >= core && armCol >= core) continue;
                if (r + 2 >= 16 && column + 2 >= 16 &&
                    (armRow >= 16 || armCol >= 16)) {
                    const unsigned id = 4*(3*(r-14)+column-14)
                                      + tile.horizontal + tile.vertical/2;
                    assert(id < 36);
                    nextShared |= Wide{1} << id;
                }
            }
            if ((incoming & tile.top) || (following & tile.middle)) continue;
            const Word g = incoming | tile.top;
            const bool x = g & 1, y = (g >> 1) & 1, z = (g >> 2) & 1;
            const bool a = (u >> r) & 1, b = (v >> r) & 1;
            if ((a && x) || (b && y)) continue;
            const bool current = a || x;
            if (r < core && current != bool((target >> r)&1)) continue;
            const unsigned nextSouth = r<core ? south : south | (unsigned(current)<<(r-core));
            self(self,r+1,following|tile.middle,tile.bottom,
                 first|(Word(b||y)<<r),second|(Word(z)<<r),nextSouth,nextShared);
        }
    };
    scan(scan,0,0,0,0,0,0,0);
    std::sort(out.begin(),out.end());
    out.erase(std::unique(out.begin(),out.end()),out.end());
    return out;
}

struct Stat {
    std::uint64_t paths = 0, arcs = 0, kept = 0;
};

Stat enumerate(unsigned cellA, unsigned cellB, std::set<Signature>& result) {
    assert(cellA < cellB && cellB < 256);
    std::array<Word,core> target;
    target.fill((Word{1}<<core)-1);
    for (unsigned cell : {cellA,cellB}) target[cell%16] &= ~(Word{1} << (cell/16));
    std::array<std::unordered_set<Wide>, core+1> front, canFinish;
    std::array<std::unordered_map<Wide,std::vector<Move>>,core> arcs;
    front[0].insert(0);
    Stat stat;
    for (unsigned c=0;c<core;++c) {
        for (Wide state : front[c]) {
            auto next = moves(c,target[c],state);
            stat.arcs += next.size();
            for (const auto& edge : next) front[c+1].insert(edge.state);
            arcs[c].emplace(state,std::move(next));
        }
    }
    canFinish[core]=std::move(front[core]);
    for (int c=core-1;c>=0;--c) {
        for (auto& [state,next]: arcs[c]) {
            std::erase_if(next,[&](const Move& e){return !canFinish[c+1].contains(e.state);});
            if (!next.empty()) canFinish[c].insert(state);
            stat.kept += next.size();
        }
    }
    auto walk = [&](auto&& self,unsigned c,Wide state,Word south,Wide shared)->void {
        if (c==core) {
            Word east=0;
            for (unsigned r=0;r<16;++r) {
                const Word digit=((state>>r)&1) | (((state>>(span+r))&1)<<1);
                east |= digit<<(2*r);
            }
            result.insert({east,south,shared});
            ++stat.paths;
            return;
        }
        for (const auto& e:arcs[c].at(state)) {
            Word nextSouth=south;
            if(c<16) nextSouth |= Word(e.south)<<(2*c);
            self(self,c+1,e.state,nextSouth,shared|e.shared);
        }
    };
    walk(walk,0,0,0,0);
    return stat;
}

int main(int argc, char** argv) {
    if(argc!=3) return 2;
    std::ifstream pairs(argv[1]);
    std::ofstream output(argv[2]);
    if(!pairs || !output) return 2;
    std::set<Signature> signatures;
    std::set<std::pair<unsigned,unsigned>> seen;
    unsigned a,b;
    while (pairs>>a>>b) {
        if(a>=b || b>=256 || !seen.emplace(a,b).second) return 2;
        const auto s=enumerate(a,b,signatures);
        std::cout<<a<<' '<<b<<' '<<s.paths<<' '<<s.arcs<<' '<<s.kept<<' '<<signatures.size()<<'\n';
    }
    if(!pairs.eof() || seen.empty())return 2;
    for(const auto& s:signatures)output<<s.east<<' '<<s.south<<' '<<s.shared<<'\n';
}
