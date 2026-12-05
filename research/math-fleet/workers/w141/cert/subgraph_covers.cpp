#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>

using Mask = std::uint32_t;
using Graph = std::vector<Mask>;

struct EmbeddingSearch {
    Graph const &pattern, &host;
    std::vector<int> image;
    std::size_t visits = 0;
    static constexpr std::size_t budget = 12000;

    bool visit(Mask pending, Mask available, std::vector<Mask> const &domains) {
        if (!pending) return true;
        if (++visits > budget) return false;
        int choice = -1, options = 100, degree = -1;
        for (Mask q = pending; q; q &= q-1) {
            int v = std::countr_zero(q);
            int count = std::popcount(domains[v] & available);
            if (!count) return false;
            int d = std::popcount(pattern[v]);
            if (count < options || (count == options && d > degree)) {
                choice=v; options=count; degree=d;
            }
        }
        Mask rest = pending & ~(1u << choice);
        for (Mask q=domains[choice]&available;q;q&=q-1) {
            int w=std::countr_zero(q);
            image[choice]=w;
            auto next = domains;
            for (Mask es=pattern[choice]&rest; es; es &= es-1) {
                int z=std::countr_zero(es);
                next[z] &= host[w];
            }
            if (visit(rest,available & ~(1u<<w),next)) return true;
            if (visits > budget) return false;
        }
        return false;
    }

    bool run() {
        if (pattern.size() > host.size()) return false;
        std::vector<Mask> domains(pattern.size(),0);
        for (std::size_t i=0;i<pattern.size();++i) {
            for (std::size_t j=0;j<host.size();++j)
                if (std::popcount(pattern[i]) <= std::popcount(host[j])) domains[i] |= 1u<<j;
            if (!domains[i]) return false;
        }
        // Every image of each adjacent vertex must have a neighbor in the host.
        bool changed;
        do {
            changed = false;
            for (std::size_t i=0;i<pattern.size();++i) {
                for (Mask q=domains[i];q;q&=q-1) {
                    int j=std::countr_zero(q);
                    for (Mask e=pattern[i];e;e&=e-1) {
                        if ((domains[std::countr_zero(e)] & host[j]) == 0) {
                            domains[i] &= ~(1u<<j); changed=true; break;
                        }
                    }
                }
                if (!domains[i]) return false;
            }
        } while(changed);
        return visit((1u<<pattern.size())-1,(1u<<host.size())-1,domains);
    }
};

int main() {
    int n;
    if (!(std::cin>>n) || n<=0 || n>256) return 2;
    std::vector<Graph> graphs;
    for(int i=0;i<n;++i) {
        int k; std::cin>>k;
        if(k<1 || k>20) return 2;
        Graph g(k);
        for (Mask &r : g) std::cin>>r;
        graphs.push_back(g);
    }
    for (int i=0;i<n;++i) for (int j=0;j<n;++j) {
        EmbeddingSearch search{graphs[i],graphs[j],std::vector<int>(graphs[i].size(),-1)};
        if (search.run()) {
            std::cout<<i<<' '<<j;
            for (auto image:search.image) std::cout<<' '<<image;
            std::cout<<'\n';
        }
    }
}
