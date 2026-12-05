// Certify a fixed-parity fiber by coloring the compatibility graph of the other parity.
// The branch order is arbitrary. Original four-term progressions are checked in all four roles.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr int n = 45;
constexpr Word full = (Word{1} << n) - 1;
constexpr Word bit(int i) { return Word{1} << i; }

struct Mixed {
    Word fixed;
    int u, v;
};

Word forbidden_next(Word chosen) {
    Word out = 0;
    for (int d = 1; 3*d<n; ++d) {
        const Word forward = chosen >> d, backward = chosen << d;
        const Word forward2 = forward >> d, backward2 = backward << d;
        out |= forward & forward2 & (forward2 >> d);
        out |= backward & forward & forward2;
        out |= backward2 & backward & forward;
        out |= (backward2 << d) & backward2 & backward;
    }
    return out;
}

class Fiber {
    std::vector<Mixed> rows;
    std::array<Word,n> compatible{};

    // Each color is a clique in the forbidden-pair graph, so at most one member
    // of a color may be chosen. The bound for every prefix is its last color.
    bool search(Word chosen, Word candidates, int need) {
        ++nodes;
        if (need == 0) { witness=chosen; return true; }
        if (std::popcount(candidates)<need) return false;
        std::array<int,n> order{}, colors{};
        int used=0, color=0;
        for (Word rest=candidates; rest;) {
            ++color;
            Word same=rest;
            while (same) {
                const int v=std::countr_zero(same);
                const Word b=bit(v);
                order[used]=v;
                colors[used++]=color;
                rest ^= b;
                same=(same ^ b) & ~compatible[v];
            }
        }
        for (int i=used-1;i>=0;--i) {
            if (colors[i]<need) return false;
            const int v=order[i];
            const Word b=bit(v), next=chosen | b;
            if (search(next, candidates & compatible[v] & ~forbidden_next(next), need-1)) return true;
            candidates ^= b;
        }
        return false;
    }

public:
    std::uint64_t nodes=0;
    Word witness=0;
    Fiber() {
        for (int d=1;3*d<2*n;d+=2) for (int a=0;a+3*d<2*n;++a) {
            const int parity=a%2;
            rows.push_back({bit((a+parity*d)/2) | bit((a+(parity+2)*d)/2),
                            (a+(1-parity)*d)/2,(a+(3-parity)*d)/2});
        }
    }
    bool possible(Word even, int need) {
        if (even>full || need<0 || need>n) throw std::invalid_argument("invalid mask or threshold");
        for (int d=1;3*d<n;++d)
            if (even & (even>>d) & (even>>(2*d)) & (even>>(3*d)))
                throw std::invalid_argument("fixed side contains an original progression");
        for (int i=0;i<n;++i) compatible[i]=full ^ bit(i);
        for (auto [fixed,u,v]:rows) if ((fixed & even)==fixed) {
            compatible[u] &= ~bit(v);
            compatible[v] &= ~bit(u);
        }
        nodes=0;witness=0;
        return search(0,full,need);
    }
};

int main(int argc,char**argv) {
    if(argc!=2 && argc!=3) return 2;
    const bool summary=argc==3 && std::string(argv[2])=="--summary";
    if(argc==3 && !summary) return 2;
    int need=std::stoi(argv[1]);
    Fiber solver;
    Word fixed;
    std::uint64_t total=0,largest=0,rows=0,extensions=0;
    while (std::cin>>fixed) {
        bool possible=solver.possible(fixed,need);
        ++rows;
        extensions+=possible;
        total+=solver.nodes;
        largest=std::max(largest,solver.nodes);
        if (!summary || possible) std::cout<<fixed<<' '<<possible<<' '<<solver.witness<<' '<<solver.nodes<<'\n';
    }
    if(summary) std::cout<<rows<<' '<<extensions<<' '<<total<<' '<<largest<<'\n';
    return std::cin.eof()?0:2;
}
