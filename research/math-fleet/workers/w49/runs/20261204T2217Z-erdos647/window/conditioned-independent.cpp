// Independent replay of the two W49 six-prefix verification windows.
// Build with g++ -std=c++20 -O3; run with size multiplier (1 or 2) and an output file.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using Wide = unsigned __int128;
constexpr int wheel = 360360;
constexpr std::array<unsigned, 6> wheel_caps{3, 2, 1, 1, 1, 1};
constexpr std::array<int, 6> first_shifts{1, 2, 3, 4, 6, 12};

std::vector<int> primes_through(int maximum) {
    std::vector<bool> composite(maximum + 1);
    std::vector<int> primes;
    for (int p = 2; p <= maximum; ++p) {
        if (composite[p]) continue;
        primes.push_back(p);
        for (int multiple = p*p; multiple <= maximum; multiple += p) composite[multiple] = true;
    }
    return primes;
}

struct DivisorMaximum {
    Wide limit;
    std::vector<int> primes;
    std::vector<int> admissible;
    std::vector<unsigned> minimum_exponents;
    unsigned maximum = 0;

    // Fill a consecutive initial segment of admissible primes with positive,
    // nonincreasing exponents. All required primes must be filled before stopping.
    void visit(std::size_t i, unsigned cap, Wide n, unsigned count) {
        if (i >= minimum_exponents.size()) maximum = std::max(maximum, count);
        if (i == admissible.size()) return;
        unsigned minimum = i < minimum_exponents.size() ? minimum_exponents[i] : 1;
        for (unsigned e = 1; e <= cap; ++e) {
            n *= admissible[i];
            if (n > limit) break;
            if (e >= minimum) visit(i + 1, e, n, count*(e+1));
        }
    }

    unsigned run(int gcd_class, unsigned forbidden) {
        admissible.clear();
        minimum_exponents.clear();
        maximum = 0;
        Wide n = 1;
        unsigned count = 1;
        std::size_t wheel_index = 0;
        unsigned mask_bit = 1;
        for (int p : primes) {
            if (p <= 13) {
                unsigned e = 0;
                while (gcd_class % p == 0) { ++e; gcd_class /= p; }
                if (e == wheel_caps.at(wheel_index++)) {
                    admissible.push_back(p);
                    minimum_exponents.push_back(e);
                } else {
                    for (unsigned j = 0; j < e; ++j) n *= p;
                    count *= e + 1;
                }
            } else if (p <= 97) {
                if (!(forbidden & mask_bit)) admissible.push_back(p);
                mask_bit <<= 1;
            } else {
                admissible.push_back(p);
            }
        }
        assert(gcd_class == 1);
        assert(std::is_sorted(minimum_exponents.rbegin(), minimum_exponents.rend()));
        Wide primorial = 1;
        for (int p : admissible) { primorial *= p; if (primorial > limit) break; }
        assert(primorial > limit);
        unsigned max_exponent = 0;
        for (Wide t = limit; t != 0; t >>= 1) ++max_exponent;
        if (n <= limit) visit(0, max_exponent, n, count);
        return maximum;
    }
};

int main(int argc, char** argv) {
    if (argc != 3 || (std::string(argv[1]) != "1" && std::string(argv[1]) != "2")) {
        std::cerr << "usage: conditioned-independent (1|2) output-offsets.txt\n";
        return 2;
    }
    Wide limit = std::stoul(argv[1]);
    for (int i = 0; i < 24; ++i) limit *= 10;
    DivisorMaximum opt{limit, primes_through(199), {}, {}, 0};
    std::vector<unsigned> unrestricted(wheel + 1);
    unsigned global_maximum = 0;
    for (int d = 1; d <= wheel; ++d) {
        if (wheel % d != 0) continue;
        unrestricted[d] = opt.run(d, 0);
        global_maximum = std::max(global_maximum, unrestricted[d]);
    }
    std::unordered_map<std::uint64_t, unsigned> maxima;
    std::ofstream out(argv[2]);
    if (!out) throw std::runtime_error("cannot open offset output");
    unsigned initial = 0, additional = 0, last = 0;
    for (unsigned k = 1; k < global_maximum; ++k) {
        int g = std::gcd(wheel, int(k));
        if (unrestricted[g] <= k + 2) continue;
        ++initial;
        if (std::find(first_shifts.begin(), first_shifts.end(), int(k)) != first_shifts.end()) continue;
        unsigned mask = 0, bit = 1;
        for (int p : opt.primes) {
            if (p < 17 || p > 97) continue;
            for (int d : first_shifts) {
                if (k % p == unsigned(d % p)) { mask |= bit; break; }
            }
            bit <<= 1;
        }
        std::uint64_t key = (std::uint64_t(g) << 32) | mask;
        auto [it, fresh] = maxima.try_emplace(key, 0);
        if (fresh) it->second = opt.run(g, mask);
        if (it->second > k + 2) { out << k << '\n'; ++additional; last = k; }
    }
    if (!out) throw std::runtime_error("offset output failed");
    std::cout << "base=" << initial << " additional=" << additional << " total="
              << additional + first_shifts.size() << " largest=" << last
              << " unique=" << maxima.size() << '\n';
}
