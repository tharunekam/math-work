#include <gmpxx.h>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using Entry = std::pair<unsigned, unsigned>;

std::vector<Entry> read_entries(unsigned count) {
    std::vector<Entry> out(count);
    for (auto &[site, weight] : out)
        if (!(std::cin >> site >> weight)) throw std::runtime_error("truncated row");
    return out;
}

int main() {
    std::ios::sync_with_stdio(false);
    const std::set<unsigned> primes{2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139};
    unsigned nf,ns,nc;
    std::uint64_t rows=0, comparisons=0, checked_digits=0, site_count=0;
    while (std::cin >> nf >> ns >> nc) {
        const auto phase=read_entries(nf), sites=read_entries(ns), caps=read_entries(nc);
        std::set<unsigned> covered;
        unsigned total=0;
        for (const auto &[p,r] : phase) {
            if (!p || r>=p) throw std::runtime_error("phase out of range");
            covered.insert(p);
        }
        for (const auto &cap : caps) covered.insert(cap.first);
        if (covered!=primes || nf+nc!=primes.size()) throw std::runtime_error("invalid coverage partition");
        for (const auto &[s,w] : sites) {
            if (s<1 || s>414 || !w) throw std::runtime_error("invalid positive site");
            total+=w;
            for (const auto &[p,r] : phase) {
                ++comparisons;
                if (s%p==r) throw std::runtime_error("ordinary fixed residue hit");
            }
        }
        const unsigned bits=std::bit_width(total)+1;
        const mpz_class mask=(mpz_class(1)<<bits)-1;
        mpz_class full=0;
        for (const auto &[s,w] : sites) full+=mpz_class(w)<<(bits*s);
        for (const auto &[p,r] : phase) {
            const mpz_class folded=full%((mpz_class(1)<<(bits*p))-1);
            const mpz_class digit=(folded>>(bits*r)) & mask;
            if (digit!=0) throw std::runtime_error("nonzero forbidden digit");
            ++checked_digits;
        }
        ++rows;site_count+=ns;
    }
    if (!std::cin.eof()) throw std::runtime_error("invalid trailing input");
    std::cout<<rows<<' '<<site_count<<' '<<comparisons<<' '<<checked_digits<<'\n';
}
