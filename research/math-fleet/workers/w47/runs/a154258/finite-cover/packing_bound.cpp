// Certify that no selection of k odd-prime residue classes covers the shifts.
// At most 128 shifts are needed. Any colliding prime is at most their diameter.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <vector>

struct Mask {
    std::uint64_t low{}, high{};
    int size() const { return std::popcount(low) + std::popcount(high); }
    void set(int i) {
        if (i < 64) low |= std::uint64_t{1} << i;
        else high |= std::uint64_t{1} << (i-64);
    }
    Mask intersect(Mask b) const { return {low & b.low, high & b.high}; }
    Mask without(Mask b) const { return {low & ~b.low, high & ~b.high}; }
};

struct Prime {
    int q, capacity;
    std::vector<Mask> classes;
};

constexpr int fallback = 2;
std::uint64_t nodes = 0, pruned = 0;

// Unused slots may each remove any two shifts, even from different residue classes.
bool cover(Mask active, int slots, const std::vector<const Prime*>& primes) {
    ++nodes;
    int total = active.size();
    if (total <= slots*fallback) return true;
    std::vector<int> gains;
    const Prime* pivot = nullptr;
    int best = fallback;
    std::vector<const Prime*> live;
    for (const Prime* p : primes) {
        int cap = fallback;
        for (Mask m : p->classes) {
            if (m.size() <= cap) break;
            cap = std::max(cap, active.intersect(m).size());
        }
        if (cap <= fallback) continue;
        live.push_back(p);
        gains.push_back(cap-fallback);
        if (cap > best) { best = cap; pivot = p; }
    }
    std::sort(gains.rbegin(), gains.rend());
    int bound = slots*fallback;
    for (int i=0; i<slots && i<(int)gains.size(); ++i) bound += gains[i];
    if (bound < total) { ++pruned; return false; }
    live.erase(std::remove(live.begin(),live.end(),pivot),live.end());
    if (cover(active,slots,live)) return true;
    // A smaller move is subsumed by one unrestricted slot in the skip branch.
    for (Mask m : pivot->classes) {
        if (m.size() <= fallback) break;
        if (active.intersect(m).size() > fallback &&
            cover(active.without(m),slots-1,live)) return true;
    }
    return false;
}

int main(int argc, char** argv) {
    if (argc != 4) return 2;
    int limit = std::atoi(argv[1]), parity = std::atoi(argv[2]), budget = std::atoi(argv[3]);
    if (limit<10 || limit>1000000 || (parity!=0 && parity!=1) || budget<0 || budget>128) return 2;
    std::vector<long long> fib{1,2};
    while (fib.back()<limit) fib.push_back(fib.back()+fib[fib.size()-2]);
    std::vector<int> a;
    for (auto s : fib) for (auto t : fib) {
        auto z = s+t*t;
        if (z<=limit && ((s|t)&1) && z%2!=parity) a.push_back((int)z);
    }
    std::sort(a.begin(),a.end()); a.erase(std::unique(a.begin(),a.end()),a.end());
    if (a.size()>128) a.resize(128);
    int width=a.back()-a.front();
    std::vector<bool> prime(width+1,true);
    for (int p=2;p*p<=width;p++) if (prime[p])
        for (int j=p*p;j<=width;j+=p) prime[j]=false;
    std::vector<Prime> all;
    for (int q=3;q<=width;q+=2) if (prime[q]) {
        std::map<int,Mask> parts;
        for (int i=0;i<(int)a.size();++i) parts[a[i]%q].set(i);
        Prime item{q,0,{}};
        for (auto [r,m] : parts) if (m.size()>fallback) item.classes.push_back(m);
        if (item.classes.empty()) continue;
        std::sort(item.classes.begin(),item.classes.end(),[](Mask x,Mask y){return x.size()>y.size();});
        item.capacity=item.classes.front().size();
        all.push_back(item);
    }
    Mask full; for(int i=0;i<(int)a.size();++i) full.set(i);
    std::vector<const Prime*> primes; for(const auto& p:all) primes.push_back(&p);
    bool feasible=cover(full,budget,primes);
    std::cout << "{\"parity\":" << parity << ",\"limit\":" << limit << ",\"largest_shift\":" << a.back()
              << ",\"shift_count\":" << a.size() << ",\"budget\":" << budget
              << ",\"relaxed_cover_feasible\":" << (feasible?"true":"false")
              << ",\"nodes\":" << nodes << ",\"capacity_cuts\":" << pruned << "}\n";
}
