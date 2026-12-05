#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

// Enumerate Frobenius orbits of unit monomials, checking each derivative at 1.
// Accepted rows give the full maximum. Every rejected row contains an actual
// derivative output and three distinct even inputs; their odd partners follow.
int main(int argc, char **argv) {
    if (argc != 3 && argc != 5)
        throw std::runtime_error("usage: sieve degree polynomial_low_bits [shard_index shard_count]");
    const int shard = argc == 5 ? std::stoi(argv[3]) : 0;
    const int shards = argc == 5 ? std::stoi(argv[4]) : 1;
    if (shards < 1 || shard < 0 || shard >= shards)
        throw std::runtime_error("invalid shard index or count");
    uint32_t ordinal = 0;
    const int n = std::stoi(argv[1]);
    if (n < 2 || n > 25) throw std::runtime_error("unsupported field size");
    const uint32_t q = uint32_t(1) << n;
    const uint32_t order = q - 1;
    const uint32_t modulus = q | uint32_t(std::stoul(argv[2], nullptr, 0));
    std::vector<uint32_t> logarithm(q, q), power(order);
    uint32_t elt = 1;
    for (uint32_t k = 0; k < order; ++k) {
        if (!elt || logarithm[elt] != q) throw std::runtime_error("nonprimitive polynomial");
        logarithm[elt] = k;
        power[k] = elt;
        elt <<= 1;
        if (elt & q) elt ^= modulus;
    }
    if (elt != 1) throw std::runtime_error("cycle not closed");

    std::vector<uint8_t> seen(q);
    std::vector<uint32_t> stamp(q), first(q), second(q);
    auto monomial = [&](uint32_t x, uint32_t d) -> uint32_t {
        if (!x) return 0;
        uint64_t e = uint64_t(d) * logarithm[x];
        uint32_t reduced = uint32_t((e >> n) + (e & order));
        if (reduced >= order) reduced -= order;
        return power[reduced];
    };
    std::cout << "d,orbit_size,uniformity_or_lower_bound,output,x0,x1,x2\n";
    unsigned orbit_count = 0;
    unsigned survivor_count = 0;
    uint64_t covered_units = 0;
    for (uint32_t d = 1; d < order; ++d) {
        if (seen[d] || std::gcd(d, order) != 1) continue;
        uint32_t index = d, length = 0;
        do {
            seen[index] = 1;
            ++length;
            index = ((index << 1) & order) | (index >> (n - 1));
        } while (index != d);
        if (ordinal++ % uint32_t(shards) != uint32_t(shard)) continue;
        ++orbit_count;
        covered_units += length;

        bool has_four = false, rejected = false;
        for (uint32_t x = 0; x < q; x += 2) {
            const uint32_t b = monomial(x, d) ^ monomial(x ^ 1, d);
            if (stamp[b] != d) {
                stamp[b] = d;
                first[b] = x;
                second[b] = q;
            } else if (second[b] == q) {
                second[b] = x;
                has_four = true;
            } else {
                std::cout << d << ',' << length << ",6," << b << ',' << first[b]
                          << ',' << second[b] << ',' << x << '\n';
                rejected = true;
                break;
            }
        }
        if (!rejected) {
            ++survivor_count;
            std::cout << d << ',' << length << ',' << (has_four ? 4 : 2) << ",,,,\n";
        }
    }
    std::cerr << "degree=" << n << " modulus=" << modulus << " units=" << covered_units
              << " orbits=" << orbit_count << " survivors=" << survivor_count << '\n';
}
