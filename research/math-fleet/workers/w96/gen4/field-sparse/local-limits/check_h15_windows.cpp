// Exact occupancy of short intervals by one affine exponential graph at the H15 prime.
// Build: c++ -O3 -std=c++17 check_h15_windows.cpp -o check_h15_windows
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <set>
#include <vector>

constexpr unsigned prime = 33287;
constexpr unsigned order = prime - 1;
constexpr unsigned generator = 5;
constexpr unsigned levels = 9;
constexpr unsigned numerator = 217102093;
constexpr unsigned denominator = 50331648;
constexpr std::array<unsigned, levels> input_ranks = {
    1, 3, 12, 65, 289, 1571, 99978, 534927, 2410920
};

struct Extremum {
    unsigned limit;
    unsigned count = 0;
    unsigned base = 0;
    unsigned slope = 0;
};

unsigned mod_pow(unsigned base, unsigned exponent) {
    unsigned result = 1;
    while (exponent) {
        if (exponent % 2) result = result * base % prime;
        base = base * base % prime;
        exponent /= 2;
    }
    return result;
}

unsigned direct_count(const Extremum& best) {
    // Independent of the interval scan: use CRT once for every exponent label.
    unsigned count = 0;
    const unsigned inverse = mod_pow(best.slope, prime-2);
    for (unsigned r = 0; r < order; ++r) {
        const unsigned y = ((mod_pow(best.base, r)+prime-1) * inverse) % prime;
        const unsigned mark = r + order * ((prime+r-y) % prime);
        assert(mark % prime == y && mark % order == r);
        if (mark <= best.limit) ++count;
    }
    return count;
}

int main() {
    for (unsigned d = 2; d*d <= prime; ++d) assert(prime % d != 0);
    std::array<unsigned, order> powers;
    powers[0] = 1;
    for (unsigned i = 1; i < order; ++i) powers[i] = powers[i-1]*generator % prime;
    assert(std::set<unsigned>(powers.begin(),powers.end()).size() == order);

    std::vector<unsigned> limits;
    for (unsigned k = 0; k < levels; ++k) {
        const unsigned scale = (k+1)*(1U<<(2*k));
        limits.push_back(input_ranks[k]);
        limits.push_back(static_cast<std::uint64_t>(numerator)*scale/denominator);
        limits.push_back(5*scale);
    }
    std::sort(limits.begin(),limits.end());
    limits.erase(std::unique(limits.begin(),limits.end()),limits.end());
    assert(limits.back() < prime*order);
    std::vector<Extremum> rows;
    for (unsigned limit : limits) rows.push_back({limit});

    std::array<unsigned, prime> inv{};
    inv[1] = 1;
    for (unsigned i = 2; i < prime; ++i) inv[i] = prime-(prime/i)*inv[prime%i]%prime;
    std::vector<unsigned> inverse_at(limits.back()+1);
    for (unsigned j = 1; j <= limits.back(); ++j) inverse_at[j] = inv[j % prime];

    std::array<unsigned, order> difference;
    std::array<unsigned, prime> histogram;
    unsigned bases = 0;
    for (unsigned u = 1; u < order/2; ++u) {
        if (std::gcd(u,order) != 1) continue;
        ++bases;
        const unsigned base = powers[u];
        unsigned power = 1;
        for (unsigned i = 0; i < order; ++i) {
            difference[i] = power-1;
            power = power*base % prime;
        }
        histogram.fill(0);
        unsigned e = 1;
        unsigned j = 1;
        for (auto& row : rows) {
            for (; j <= row.limit; ++j) {
                // p|j and G^j=1 cannot both occur before the full period.
                const unsigned slope = (difference[e]*inverse_at[j]) % prime;
                ++histogram[slope];
                if (++e == order) e = 0;
            }
            const auto pos = std::max_element(histogram.begin()+1,histogram.end());
            if (1+*pos > row.count) {
                row.count = 1+*pos;
                row.base = base;
                row.slope = pos-histogram.begin();
            }
        }
    }
    assert(bases == 7040);
    std::cout << "limit,count,base,slope\n";
    for (const auto& row : rows) {
        assert(row.count == direct_count(row));
        std::cout << row.limit << ',' << row.count << ',' << row.base << ',' << row.slope << '\n';
    }
}
