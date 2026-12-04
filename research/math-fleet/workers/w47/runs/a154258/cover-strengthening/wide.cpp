#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <set>
#include <vector>

using U = std::uint64_t;
constexpr int words = 16;
constexpr int max_shifts = 64 * words;

struct Mask {
    std::array<U, words> bits{};
    void add(int i) { bits[i/64] |= U{1} << (i%64); }
    int size() const {
        int result = 0;
        for (auto word : bits) result += std::popcount(word);
        return result;
    }
    int hits(const Mask& other) const {
        int result = 0;
        for (int i = 0; i < words; ++i)
            result += std::popcount(bits[i] & other.bits[i]);
        return result;
    }
    Mask without(const Mask& other) const {
        Mask result;
        for (int i = 0; i < words; ++i) result.bits[i] = bits[i] & ~other.bits[i];
        return result;
    }
};

struct Class { Mask mask; int size; };
struct Prime { U q; std::vector<Class> classes; };
struct Search {
    int free_cap;
    U nodes = 0, cuts = 0;
    bool possible(const Mask& active, int k, const std::vector<const Prime*>& primes) {
        ++nodes;
        int n = active.size();
        if (n <= k * free_cap) return true;
        if (k == 0) return false;
        std::vector<int> gains;
        std::vector<const Prime*> live;
        int best = free_cap;
        const Prime* pivot = nullptr;
        for (const Prime* p : primes) {
            int cap = free_cap;
            for (const auto& c : p->classes) {
                if (c.size <= cap) break;
                cap = std::max(cap, active.hits(c.mask));
            }
            if (cap > free_cap) {
                live.push_back(p);
                gains.push_back(cap-free_cap);
                if (cap > best) { best = cap; pivot = p; }
            }
        }
        if (int(gains.size()) > k) {
            std::nth_element(gains.begin(), gains.begin()+k, gains.end(), std::greater<int>());
            gains.resize(k);
        }
        int bound = k * free_cap;
        for (int g : gains) bound += g;
        if (bound < n) { ++cuts; return false; }
        live.erase(std::remove(live.begin(),live.end(),pivot),live.end());
        if (possible(active,k,live)) return true;
        for (const auto& c : pivot->classes)
            if (active.hits(c.mask) > free_cap && possible(active.without(c.mask), k-1, live))
                return true;
        return false;
    }
};

std::vector<U> witness_shifts(U height, int parity) {
    std::vector<U> fib{1,2};
    while (fib.back() < height) fib.push_back(fib.back()+fib[fib.size()-2]);
    std::set<U> uniq;
    for (U s : fib) for (U t : fib) {
        if (s > height || t > (height-s)/t || ((s|t)&1)==0) continue;
        U u = s+t*t;
        if (int(u%2) != parity) uniq.insert(u);
    }
    return {uniq.begin(),uniq.end()};
}

std::vector<Prime> colliders(const std::vector<U>& shifts, int free_cap) {
    // If a residue hits free_cap+1 points, two of them belong to the same bucket.
    // It is therefore sufficient to factor differences inside free_cap buckets.
    std::set<U> diffs;
    U m=shifts.size();
    for (U i=0; i<m; ++i)
        for (U j=i+1; j<m && i*free_cap/m==j*free_cap/m; ++j)
            diffs.insert(shifts[j]-shifts[i]);
    std::vector<U> trial;
    U width = shifts.back()-shifts.front();
    for (U p=3; p*p<=width; p+=2) {
        bool prime=true;
        for (U q:trial) {
            if (q*q>p) break;
            if (p%q==0) {prime=false;break;}
        }
        if (prime) trial.push_back(p);
    }
    std::set<U> candidates;
    for (U d:diffs) {
        d >>= std::countr_zero(d);
        for (U q:trial) {
            if (q*q>d) break;
            if (d%q) continue;
            candidates.insert(q);
            do {d/=q;} while (d%q==0);
        }
        if (d>1) candidates.insert(d);
    }
    std::vector<Prime> out;
    for (U q:candidates) {
        // Sorting residues avoids allocating a 1024-bit mask for singleton classes.
        std::vector<std::pair<U,int>> residues;
        residues.reserve(m);
        for (U i=0;i<m;++i) residues.emplace_back(shifts[i]%q, i);
        std::sort(residues.begin(),residues.end());
        Prime p{q,{}};
        for (U a=0,b; a<m; a=b) {
            b=a+1;
            while (b<m && residues[b].first==residues[a].first) ++b;
            if (int(b-a)<=free_cap) continue;
            Mask mask;
            for (U i=a;i<b;++i) mask.add(residues[i].second);
            p.classes.push_back({mask,int(b-a)});
        }
        if (!p.classes.empty()) {
            std::sort(p.classes.begin(),p.classes.end(),[](const Class& a,const Class& b){
                return a.size>b.size;
            });
            out.push_back(std::move(p));
        }
    }
    return out;
}

int main(int argc,char**argv) {
    if (argc!=5) return 2;
    U height=std::stoull(argv[1]);
    int parity=std::stoi(argv[2]),budget=std::stoi(argv[3]),cap=std::stoi(argv[4]);
    if (height<10 || height>10000000000000ULL || (parity!=0&&parity!=1) ||
        budget<0 || budget>100 || cap<1 || cap>32) return 2;
    auto shifts=witness_shifts(height,parity);
    if (shifts.empty() || shifts.size()>max_shifts) return 2;
    auto all=colliders(shifts,cap);
    std::vector<const Prime*> ps;
    for (const auto& p:all) ps.push_back(&p);
    Mask active;
    for (int i=0;i<int(shifts.size());++i) active.add(i);
    Search search{cap};
    bool result=search.possible(active,budget,ps);
    std::cout<<"{\"height\":"<<height<<",\"parity\":"<<parity<<",\"budget\":"<<budget
             <<",\"fallback\":"<<cap<<",\"retained_primes\":"<<all.size()
             <<",\"shift_count\":"<<shifts.size()<<",\"largest_shift\":"<<shifts.back()
             <<",\"feasible\":"<<(result?"true":"false")<<",\"nodes\":"<<search.nodes
             <<",\"cuts\":"<<search.cuts<<"}\n";
}
