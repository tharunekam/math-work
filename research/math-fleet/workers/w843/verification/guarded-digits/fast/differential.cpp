#include <gmpxx.h>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

using PackedInteger = mpz_class;
using Pair = std::pair<unsigned, unsigned>;

std::vector<Pair> read_pairs(unsigned count) {
    std::vector<Pair> result(count);
    for (auto &[a,b] : result)
        if (!(std::cin >> a >> b)) throw std::runtime_error("missing input pair");
    return result;
}

int main() {
    std::ios::sync_with_stdio(false);
    std::cin.tie(nullptr);
    unsigned fixed_count, sample_count, cap_count, leaves = 0, top_bits = 0;
    uint64_t histograms = 0, digits = 0;
    const std::set<unsigned> primes = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139};
    while (std::cin >> fixed_count >> sample_count >> cap_count) {
        auto fixed = read_pairs(fixed_count);
        auto sites = read_pairs(sample_count);
        auto caps = read_pairs(cap_count);
        std::set<unsigned> moduli;
        uint64_t weight = 0, cap_sum = 0;
        for (auto [p,r] : fixed) {
            if (r >= p) throw std::runtime_error("invalid fixed class");
            moduli.insert(p);
        }
        for (auto [p,c] : caps) {moduli.insert(p); cap_sum += c;}
        if (moduli != primes) throw std::runtime_error("prime set differs");
        for (auto [s,w] : sites) {
            if (s < 1 || s > 414) throw std::runtime_error("site outside interval");
            for (auto [p,r] : fixed)
                if (s % p == r) throw std::runtime_error("site covered by fixed class");
            weight += w;
        }
        if (weight <= cap_sum) throw std::runtime_error("missing strict margin");
        unsigned bits = std::bit_width(weight) + 1;
        top_bits = std::max(top_bits, bits);
        if (bits > 21) throw std::runtime_error("unexpected radix");
        unsigned mask = (1U << bits) - 1;
        PackedInteger full = 0;
        for (auto [s,w] : sites) full += PackedInteger(w) << (bits*s);
        for (auto [p,c] : caps) {
            std::vector<unsigned> ordinary(p);
            PackedInteger expanded = 0;
            for (auto [s,w] : sites) {
                unsigned r = s % p;
                ordinary[r] += w;
                expanded += PackedInteger(w) << (bits*r);
            }
            const PackedInteger modulus = (PackedInteger(1) << (bits*p)) - 1;
            const PackedInteger ones = modulus / mask;
            const unsigned high = 1U << (bits-1);
            const PackedInteger flags = high * ones;
            PackedInteger cyclic = full % modulus;
            if (c >= high || (cyclic & flags) != 0 || ((cyclic+(high-1-c)*ones) & flags) != 0)
                throw std::runtime_error("guarded comparison rejects an original row");
            if (cyclic != expanded) throw std::runtime_error("cyclic representation differs");
            for (auto w : ordinary) {
                if (w != PackedInteger(cyclic & mask).get_ui() || w > c)
                    throw std::runtime_error("residue digit or cap disagrees");
                cyclic >>= bits;
            }
            if (cyclic != 0) throw std::runtime_error("extra high digits");
            ++histograms;
            digits += p;
        }
        ++leaves;
    }
    if (!std::cin.eof()) throw std::runtime_error("invalid trailing input");
    std::cout << leaves << ' ' << histograms << ' ' << digits << ' ' << top_bits << '\n';
}
