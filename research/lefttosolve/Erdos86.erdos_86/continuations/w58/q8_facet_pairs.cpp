// Fixed-axis joins of two square-free 304-edge seven-cubes.
// Compile with g++ -std=c++20 -O3 q8_facet_pairs.cpp -o q8_facet_pairs.
#include <array>
#include <bit>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Word = std::uint64_t;
using Adj = std::array<Word,64>;
using Row = std::array<Word,7>;
using Translations = std::array<Adj,128>;

static void require(bool ok, const char *message) {
    if (!ok) throw std::runtime_error(message);
}

static int number(const std::string &s) {
    std::size_t pos = 0;
    int x = std::stoi(s, &pos);
    require(pos == s.size(), "invalid integer argument");
    return x;
}

static int slot(int x, int i) {
    return (x & ((1 << i)-1)) | ((x >> (i+1)) << i);
}

static bool edge(const Row &g, int x, int i) {
    return (g[i] >> slot(x,i)) & 1;
}

static Row parse(std::string s) {
    require(s.size() <= 112 && s.find_first_not_of("0123456789abcdefABCDEF") == std::string::npos,
            "invalid seven-cube mask");
    s.insert(0,112-s.size(),'0');
    Row g{};
    int total = 0;
    for (int i = 0; i < 7; ++i) {
        g[i] = std::stoull(s.substr((6-i)*16,16),nullptr,16);
        total += std::popcount(g[i]);
    }
    require(total == 304,"facet has wrong edge count");
    for (int i = 0; i < 7; ++i) for (int j = i+1; j < 7; ++j) {
        for (int x = 0; x < 128; ++x) if (!(x & ((1<<i)|(1<<j)))) {
            require(!(edge(g,x,i) && edge(g,x,j) && edge(g,x^(1<<j),i) &&
                      edge(g,x^(1<<i),j)), "input facet contains a square");
        }
    }
    return g;
}

static Translations translates(const Row &g) {
    Translations result{};
    for (int t = 0; t < 128; ++t) for (int i = 0; i < 64; ++i) {
        // Both parity classes are indexed by the first six bits.
        int even = i | ((std::popcount(unsigned(i)) & 1) << 6);
        for (int d = 0; d < 7; ++d) if (edge(g,even^t,d))
            result[t][i] |= Word(1) << ((even^(1<<d)) & 63);
    }
    return result;
}

struct Matcher {
    Adj adj{};
    std::array<int,64> rightMate{},leftMate{};
    int matched = 0;

    bool augment(int left, Word &visited) {
        Word available = adj[left] & ~visited;
        while (available) {
            int r = std::countr_zero(available);
            Word bit = Word(1) << r;
            visited |= bit;
            if (rightMate[r] < 0 || augment(rightMate[r],visited)) {
                leftMate[left] = r;
                rightMate[r] = left;
                return true;
            }
            available &= ~visited;
        }
        return false;
    }

    // Either return a matching of size cutoff, or return a maximum matching.
    int solve(const Adj &a, const Adj &b, int cutoff) {
        rightMate.fill(-1);
        leftMate.fill(-1);
        matched = 0;
        Word free = ~Word(0);
        for (int i = 0; i < 64; ++i) {
            adj[i] = a[i] & b[i];
            Word options = adj[i] & free;
            if (options) {
                int r = std::countr_zero(options);
                free ^= Word(1) << r;
                rightMate[r] = i;
                leftMate[i] = r;
                if (++matched == cutoff) return matched;
            }
        }
        for (int i = 0; i < 64; ++i) if (leftMate[i] < 0) {
            Word visited = 0;
            if (augment(i,visited) && ++matched == cutoff) return matched;
        }
        return matched;
    }

    // Alternating reachability gives the complement of a minimum vertex cover.
    std::array<Word,2> independent() const {
        Word seenL = 0, seenR = 0;
        for (int i=0; i<64; ++i) if (leftMate[i] < 0) seenL |= Word(1)<<i;
        Word todo=seenL;
        while (todo) {
            int i=std::countr_zero(todo);
            todo &= todo-1;
            Word discovered=adj[i]&~seenR;
            seenR |= discovered;
            while(discovered) {
                int r=std::countr_zero(discovered);
                discovered &= discovered-1;
                require(rightMate[r]>=0,"augmenting path remains");
                Word b=Word(1)<<rightMate[r];
                if (!(seenL&b)) {seenL|=b;todo|=b;}
            }
        }
        Word independentR=~seenR;
        require(std::popcount(seenL)+std::popcount(independentR)==128-matched,
                "primal and dual sizes differ");
        for(int i=0;i<64;++i) if (seenL>>i&1)
            require(!(adj[i]&independentR),"invalid independent set");
        return {seenL, independentR};
    }
};

int main(int argc,char**argv) {
    try {
        require(argc==5,"usage: program masks first-index past-index target-edges (zero for exact maximum)");
        int first=number(argv[2]),last=number(argv[3]),target=number(argv[4]);
        std::ifstream file(argv[1]);
        require(bool(file),"cannot open masks");
        std::vector<Translations> graphs;
        for (std::string s; file>>s;) graphs.push_back(translates(parse(s)));
        require(0<=first && first<last && last<=int(graphs.size()),"invalid base interval");
        require(target==0 || (672<=target && target<=736),"invalid edge threshold");
        std::array<std::uint64_t,65> matches{};
        std::uint64_t tested=0;
        int best=-1, bestI=-1,bestJ=-1,bestT=-1;
        std::array<Word,2> keep{};
        int cutoff=target ? 737-target : 65;
        Matcher matching;
        for (int i=first; i<last; ++i) for (int j=i; j<int(graphs.size()); ++j)
            for (int t=0;t<128;++t) {
                int size=matching.solve(graphs[i][0],graphs[j][t],cutoff);
                ++tested;
                ++matches[size];
                if (size<cutoff && 736-size>best) {
                    best=736-size;bestI=i;bestJ=j;bestT=t;keep=matching.independent();
                    if (!target) cutoff=size; // search remaining placements for strict improvement.
                }
            }
        std::cout<<"inputs "<<graphs.size()<<" first "<<first<<" past "<<last<<" target "<<target
                 <<" translations 128 unordered_alignments "<<tested<<"\n";
        std::cout<<"matching_sizes_returned";
        for(int i=0;i<=64;++i) if(matches[i])std::cout<<" "<<i<<":"<<matches[i];
        std::cout<<"\n";
        if(best>=0) {
            std::cout<<"maximum "<<best<<" first_index "<<bestI<<" second_index "<<bestJ
                     <<" translated_by "<<bestT<<" independent_even "<<std::hex<<keep[0]
                     <<" independent_odd "<<keep[1]<<std::dec<<"\n";
        } else std::cout<<"maximum_below "<<target<<"\n";
    } catch(const std::exception &e) {
        std::cerr<<e.what()<<"\n";return 1;
    }
}
