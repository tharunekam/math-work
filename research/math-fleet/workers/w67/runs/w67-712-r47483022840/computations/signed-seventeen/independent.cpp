#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <vector>

// Directly enumerates every partially oriented graph of order five and six.
struct Graph {
    int size;
    std::array<uint8_t, 6> outgoing{};
    std::vector<std::pair<int,int>> pairs;
    uint64_t total{}, validMixed{}, validAll{};
    bool fork(int a, int b, int c) const {
        for (auto [centre, mask] : {std::pair{a,(1<<b)|(1<<c)},
                                    std::pair{b,(1<<a)|(1<<c)},
                                    std::pair{c,(1<<a)|(1<<b)}}) {
            if ((outgoing[centre] & mask) == mask) return true;
        }
        return false;
    }
    void inspect() {
        ++total;
        for (int i=2;i<size;++i) {
            if (!fork(0,1,i)) return;
            for (int j=i+1;j<size;++j)
                if (fork(0,i,j) || fork(1,i,j)) return;
        }
        ++validMixed;
        for (int i=2;i<size;++i)
            for (int j=i+1;j<size;++j)
                for (int k=j+1;k<size;++k)
                    if (!fork(i,j,k)) return;
        ++validAll;
    }
    void enumerate(size_t p) {
        if (p==pairs.size()) { inspect(); return; }
        auto [i,j]=pairs[p];
        enumerate(p+1);
        outgoing[i]|=1<<j; enumerate(p+1); outgoing[i]^=1<<j;
        outgoing[j]|=1<<i; enumerate(p+1); outgoing[j]^=1<<i;
    }
    void run() {
        for (int i=0;i<size;++i) for (int j=i+1;j<size;++j) pairs.emplace_back(i,j);
        enumerate(0);
    }
};
int main() {
    for (int n:{5,6}) {
        Graph g{n};g.run();
        std::printf("order=%d orientations=%llu mixed_conditions=%llu mixed_and_all_light_forks=%llu\n",
            n,(unsigned long long)g.total,(unsigned long long)g.validMixed,(unsigned long long)g.validAll);
        assert(g.validMixed>0 && (g.validAll>0)==(n==5));
    }
    // Independent minimum over integral path endpoint degree and nonedge codegree
    // sequences using an exact dynamic programming recurrence.
    constexpr int inf=10000000;
    for (int e=44;e<=64;++e) {
        auto dp=[&](int slots,int maxDegree,int units) {
            std::vector<int> a(units+1,inf),b; a[0]=0;
            for (int z=0;z<slots;++z) {
                b.assign(units+1,inf);
                for (int k=0;k<=maxDegree;++k) for (int j=k;j<=units;++j)
                    b[j]=std::min(b[j],a[j-k]+k*(k-1)/2);
                a.swap(b);
            }
            return a[units];
        };
        int P=dp(16,15,2*e), low=dp(120-e,14,P), high=6*(e-44);
        assert(low>high);
        if (e==44 || e==64) std::printf("edges=%d minimum_paths=%d doubled_cycle_lower=%d doubled_cycle_upper=%d\n",e,P,low,high);
    }
}
