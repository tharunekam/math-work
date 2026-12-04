// Exhaust subsets of an affine square board that can have at most one rare length.
// Standard input supplies positive Gram forms from gram_forms.py for the compile-time GRID_SIDE.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <map>
#include <vector>

using Mask = std::uint64_t;
#ifndef GRID_SIDE
#define GRID_SIDE 5
#endif
constexpr int side = GRID_SIDE;
static_assert(side >= 2 && side <= 7);
constexpr int sites = side*side;
constexpr Mask board = (Mask(1) << sites) - 1;
using Row = std::array<Mask, sites>;

static int bitCount(Mask x) { return __builtin_popcountll(x); }

struct Search {
    std::array<std::array<int,sites>,sites> colour{};
    std::vector<int> keys, full;
    std::array<unsigned long long,sites+1> leaves{};
    int target = 0;
    int a = 0, b = 0, c = 0;

    bool test(Mask chosen) {
        ++leaves[target];
        std::vector<int> counts(full.size());
        for (Mask x = chosen; x; x &= x-1) {
            int i = __builtin_ctzll(x);
            for (Mask y = x & (x-1); y; y &= y-1)
                ++counts[colour[i][__builtin_ctzll(y)]];
        }
        int rare = 0;
        for (int e : counts) if (e && e <= target) ++rare;
        if (rare >= 2) return false;
        std::cout << "COUNTEREXAMPLE n=" << target << " mask=" << chosen
                  << " Gram=" << a << "," << b << "," << c << " pairs";
        for (std::size_t i=0;i<keys.size();++i) if (counts[i])
            std::cout << " " << keys[i] << ":" << counts[i];
        std::cout << std::endl;
        return true;
    }

    bool cliques(const Row& adj, Mask candidates, Mask chosen, int needed) {
        while (bitCount(candidates) >= needed) {
            if (bitCount(candidates)==needed) {
                // Only one possible completion; verify every remaining pair.
                for (Mask v=candidates;v;v&=v-1) {
                    int i=__builtin_ctzll(v);
                    if (((v & (v-1)) & ~adj[i]) != 0) return false;
                }
                return test(chosen | candidates);
            }
            int v=__builtin_ctzll(candidates);
            Mask bit=Mask(1)<<v;
            candidates ^= bit;
            if (needed==1) {
                if (test(chosen | bit)) return true;
            } else if (cliques(adj,candidates & adj[v],chosen | bit,needed-1)) return true;
        }
        return false;
    }

    bool checkForm(int low) {
        std::map<int,int> index;
        keys.clear(); full.clear();
        for(int i=0;i<sites;++i) for(int j=0;j<i;++j) {
            int x=i%side-j%side, y=i/side-j/side;
            int q=a*x*x+b*x*y+c*y*y;
            auto [it,inserted]=index.emplace(q,static_cast<int>(index.size()));
            if(inserted) { keys.push_back(q); full.push_back(0); }
            int k=it->second;
            colour[i][j]=colour[j][i]=k;
            ++full[k];
        }
        for(target=low;target<=sites;++target) {
            Row common{};
            std::vector<Row> byColour(keys.size());
            for(int i=0;i<sites;++i) for(int j=0;j<i;++j) {
                int k=colour[i][j];
                auto& g=full[k]>target ? common : byColour[k];
                g[i] |= Mask(1)<<j; g[j] |= Mask(1)<<i;
            }
            // If all edges have globally frequent colours, any selected exceptional
            // graph contains the clique. Handle the no-exceptional-colour case explicitly.
            if (std::none_of(full.begin(),full.end(),[this](int e){return e<=target;}))
                if (cliques(common,board,0,target)) return true;
            for(std::size_t k=0;k<keys.size();++k) if(full[k]<=target) {
                Row adj;
                Mask possible=board;
                for(int i=0;i<sites;++i) {
                    adj[i]=common[i] | byColour[k][i];
                    if (bitCount(adj[i])<target-1) possible ^= Mask(1)<<i;
                }
                if(cliques(adj,possible,0,target)) return true;
            }
        }
        return false;
    }
};

int main(int argc,char**argv) {
    int low=argc==2 ? std::stoi(argv[1]) : 15;
    if(low<4 || low>sites) return 2;
    Search run;
    unsigned forms=0;
    while(std::cin>>run.a>>run.b>>run.c) {
        if (run.a<=0 || run.b*run.b>=4*run.a*run.c) return 2;
        if(run.checkForm(low)) return 1;
        ++forms;
    }
    if(!forms) return 2;
    std::cout << "forms " << forms << " side " << side << "\n";
    for(int n=low;n<=sites;++n)
        std::cout << "n " << n << " candidate cliques checked (including repeats) "
                  << run.leaves[n] << " counterexamples 0\n";
}
