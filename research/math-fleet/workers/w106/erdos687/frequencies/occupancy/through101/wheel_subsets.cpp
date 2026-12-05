#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Sites = std::vector<int>;
using Wide = unsigned __int128;
using Small = std::uint64_t;
using Half = std::array<Small, 12>;
using Moments = std::array<Wide, 35>;

std::string decimal(Wide n) {
    std::string result;
    do { result.push_back(static_cast<char>('0' + n % 10)); n /= 10; } while (n);
    std::reverse(result.begin(), result.end());
    return result;
}

Sites primes_to(int n) {
    Sites result;
    for (int i = 2; i <= n; ++i) {
        bool prime = true;
        for (int d = 2; d * d <= i; ++d) if (i % d == 0) { prime = false; break; }
        if (prime) result.push_back(i);
    }
    return result;
}

Sites normalized(Sites sites) {
    if (sites.empty()) return sites;
    const int first = sites.front();
    for (int &j : sites) j -= first;
    Sites reflected(sites.rbegin(), sites.rend());
    for (int &j : reflected) j = sites.back() - j;
    return std::min(sites, reflected);
}

std::vector<Half> masks(const Sites &sites, int start, int length, const Sites &active) {
    std::vector<Half> table(1U << length);
    for (unsigned i = 0; i < table.size(); ++i) {
        if (!i) continue;
        auto prev = i & (i - 1);
        int j = sites[start + std::countr_zero(i)];
        for (unsigned r = 0; r < active.size(); ++r) {
            table[i][r] = table[prev][r] | (Small{1} << (j % active[r]));
        }
    }
    return table;
}

template<std::size_t Rows>
Moments count_subsets(const Sites &sites, const Sites &active) {
    const int left = sites.size() / 2;
    auto a = masks(sites, 0, left, active);
    auto b = masks(sites, left, sites.size() - left, active);
    std::vector<unsigned> size(b.size());
    for (unsigned i = 0; i < b.size(); ++i) size[i] = std::popcount(i);
    Moments result{};
    for (unsigned i = 0; i < a.size(); ++i) {
        auto *out = result.data() + std::popcount(i);
        for (unsigned j = 0; j < b.size(); ++j) {
            Small product = 1;
            for (unsigned r = 0; r < Rows; ++r)
                product *= active[r] - std::popcount(a[i][r] | b[j][r]);
            out[size[j]] += product;
        }
    }
    return result;
}

template<std::size_t N = 0>
Moments dispatch(const Sites &s, const Sites &active) {
    if (N == active.size()) return count_subsets<N>(s, active);
    if constexpr (N < 12) return dispatch<N+1>(s, active);
    throw std::runtime_error("too many small-prime classes");
}

// p is the larger window length in the consecutive pair. It may be composite.
void step(int p, int wheel) {
    // The wheel includes 2, so every offset in a profile has the same parity.
    // When 2q >= p, distinct offsets in [0,p) stay distinct modulo the odd q.
    // Those primes contribute q-k after grouping by subset cardinality k.
    if (p < 11 || p > 101 || (wheel != 30 && wheel != 210))
        throw std::runtime_error("step exceeds the proved arithmetic bounds");
    Sites small;
    for (int q : primes_to(p)) if (wheel % q != 0 && 2*q < p) small.push_back(q);
    Wide small_product = 1;
    for (auto q : small) small_product *= q;
    if (small_product > UINT64_MAX) throw std::runtime_error("small product exceeds 64 bits");
    std::map<Sites, std::array<int,2>> types;
    for (int side = 0; side < 2; ++side) {
        for (int i = 0; i < wheel; ++i) {
            Sites s;
            for (int j = 0; j < p - 1 + side; ++j)
                if (std::gcd(i+j, wheel) == 1) s.push_back(j);
            if (s.size() > 30) throw std::runtime_error("profile overflow");
            ++types[normalized(s)][side];
        }
    }
    // Each profile has at most 2^30 subsets. For either side the multiplicities
    // sum to at most 210. With small_product < 2^64 the total stays below 2^102.
    // The Python driver handles every remaining prime with arbitrary precision.
    std::array<Moments,2> total{};
    for (const auto &[s, mult] : types) {
        Sites active, free;
        for (int q : small) {
            Small residue_set = 0;
            for (int j : s) residue_set |= Small{1} << (j % q);
            (std::popcount(residue_set) == static_cast<int>(s.size()) ? free : active).push_back(q);
        }
        auto grouped = dispatch(s,active);
        for (unsigned k = 0; k <= s.size(); ++k) {
            for (int q : free) grouped[k] *= q-k;
            for (int side = 0; side < 2; ++side) total[side][k] += grouped[k]*mult[side];
        }
    }
    for (int side = 0; side < 2; ++side) {
        std::cout << p << ' ' << wheel << ' ' << side;
        for (auto x : total[side]) std::cout << ' ' << decimal(x);
        std::cout << '\n';
    }
}

int main(int argc,char **argv) {
    if(argc != 3) return 2;
    step(std::atoi(argv[1]),std::atoi(argv[2]));
}
