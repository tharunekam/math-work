// Enumerate the square-factor and primitive Pythagorean branches for two coefficient shapes.
// Usage: census ROOT_GAP_LIMIT EUCLID_PARAMETER_LIMIT > witnesses.tsv
#include <algorithm>
#include <array>
#include <cmath>
#include <charconv>
#include <string_view>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <tuple>
#include <vector>

using U = std::uint64_t;
using Wide = __uint128_t;
using Key = std::tuple<int, U, U>; // middle coefficient offset (1 or 2), base a, input x
using Solutions = std::map<Key, unsigned>;

bool is_square(Wide value) {
    U root = static_cast<U>(std::sqrt(static_cast<long double>(value)));
    while (Wide(root + 1) * (root + 1) <= value) ++root;
    while (Wide(root) * root > value) --root;
    return Wide(root) * root == value;
}

std::vector<unsigned> primes_through(unsigned limit) {
    std::vector<bool> composite(limit + 1, false);
    std::vector<unsigned> primes;
    for (unsigned i = 2; i <= limit; ++i) {
        if (composite[i]) continue;
        primes.push_back(i);
        for (U j = U(i) * i; j <= limit; j += i) composite[j] = true;
    }
    return primes;
}

std::vector<U> divisors(U number, const std::vector<unsigned>& primes) {
    std::vector<U> out{1};
    for (unsigned prime : primes) {
        if (U(prime) * prime > number) break;
        if (number % prime) continue;
        std::size_t old_size = out.size();
        U power = 1;
        do {
            number /= prime;
            power *= prime;
            for (std::size_t j = 0; j < old_size; ++j) out.push_back(out[j] * power);
        } while (number % prime == 0);
    }
    if (number > 1) {
        std::size_t old_size = out.size();
        for (std::size_t j = 0; j < old_size; ++j) out.push_back(out[j] * number);
    }
    return out;
}

struct Counts {
    U sums[2][3]{};
    U integral[2][3]{};
    U hits[2][3]{};
    U primitive[2]{};
    U primitive_hits[2]{};
};

// An integral low coefficient fixes the base. The last test is an exact square check.
bool check_square_candidate(const std::array<int, 3>& offsets, int index, int low,
                            unsigned kernel, U h, U k, U quotient, U& base, U& input,
                            bool& integral) {
    integral = false;
    if (k <= h || (k-h)%2 || (h*k)%quotient) return false;
    input = h*k/quotient;
    U u = (k-h)/2;
    Wide first = Wide(kernel)*u*u;
    if (first <= 1 || (first-1)%input) return false;
    Wide low_coefficient = (first-1)/input;
    if (low_coefficient <= static_cast<unsigned>(low)) return false;
    base = static_cast<U>(low_coefficient - low);
    integral = true;
    return is_square((Wide(base) + offsets[index])*input + 1);
}

void square_branches(unsigned limit, const std::vector<unsigned>& primes, Solutions& result, Counts& counts) {
    for (int middle : {1, 2}) {
        std::array<int, 3> offsets{0, middle, 3};
        for (int square = 0; square < 3; ++square) {
            int low = std::min(offsets[(square + 1) % 3], offsets[(square + 2) % 3]);
            int high = std::max(offsets[(square + 1) % 3], offsets[(square + 2) % 3]);
            int gap = high - low;
            int shift = offsets[square] - low;
            for (int kernel = 1; kernel <= gap; ++kernel) {
                // Each gap is 1, 2 or 3, so all its positive divisors are squarefree.
                if (gap % kernel) continue;
                int q = gap / kernel;
                for (U h = 1; h <= limit; ++h) {
                    auto polynomial = static_cast<std::int64_t>(U(kernel)*h*h) - 4;
                    std::vector<U> sums;
                    if (polynomial != 0) {
                        sums = divisors(U(q) * std::abs(polynomial), primes);
                    } else {
                        // Follows from |D*u + 2*shift| <= |4*shift*(D-shift)|
                        // when D*u + 2*shift is positive; otherwise the same u bound holds.
                        U max_u = (std::abs(4 * shift * (gap - shift)) + 2 * std::abs(shift)) / gap;
                        for (U u = 1; u <= max_u; ++u) sums.push_back(2*u + h);
                    }
                    for (U k : sums) {
                        ++counts.sums[middle-1][square];
                        U a = 0, x = 0;
                        bool integral = false;
                        if (check_square_candidate(offsets, square, low, kernel, h, k, q,
                                                   a, x, integral)) {
                            result[{middle, a, x}] |= 1u << square;
                            ++counts.hits[middle-1][square];
                        }
                        if (integral) ++counts.integral[middle-1][square];
                    }
                }
            }
        }
    }
}

void pythagorean_branch(unsigned limit, Solutions& result, Counts& counts) {
    for (U m = 2; m <= limit; ++m) {
        for (U n = 1 + (m % 2); n < m; n += 2) {
            if (std::gcd(m,n) != 1) continue;
            U u = m*m - n*n;
            U w = 2*m*n;
            U u2 = u*u;
            U twice_w2 = 2*w*w;
            if (u2 == twice_w2) continue;
            int middle = twice_w2 > u2 ? 1 : 2;
            U x = twice_w2 > u2 ? twice_w2 - u2 : u2 - twice_w2;
            U first = 3*std::min(u2,twice_w2);
            ++counts.primitive[middle-1];
            if (first > x && (first-1) % x == 0) {
                result[{middle,(first-1)/x,x}] |= 8;
                ++counts.primitive_hits[middle-1];
            }
        }
    }
}

bool parse_limit(std::string_view input, unsigned maximum, unsigned& value) {
    auto [end, error] = std::from_chars(input.data(), input.data()+input.size(), value);
    return error == std::errc{} && end == input.data()+input.size() && value && value <= maximum;
}

#ifndef GAP3_SELF_TEST
int main(int argc, char** argv) {
    unsigned gap_limit, parameter_limit;
    if (argc != 3 || !parse_limit(argv[1], 100000, gap_limit)
                  || !parse_limit(argv[2], 20000, parameter_limit)) return 2;
    auto primes = primes_through(2*gap_limit + 4);
    Solutions result;
    Counts counts;
    square_branches(gap_limit, primes, result, counts);
    pythagorean_branch(parameter_limit, result, counts);
    std::cout << "middle\ta\tx\tmask\n";
    for (const auto& [key, mask] : result) {
        auto [middle, a, x] = key;
        std::cout << middle << '\t' << a << '\t' << x << '\t' << mask << '\n';
    }
    std::cerr << "middle\tsquare_index\tdivisor_sums\tpositive_integral_bases\twitnesses\n";
    for (int shape=0; shape<2; ++shape)
        for (int index=0; index<3; ++index)
            std::cerr << shape+1 << '\t' << index << '\t' << counts.sums[shape][index]
                      << '\t' << counts.integral[shape][index] << '\t' << counts.hits[shape][index] << '\n';
    std::cerr << "middle\tprimitive_pairs\twitnesses\n";
    for (int shape=0; shape<2; ++shape)
        std::cerr << shape+1 << '\t' << counts.primitive[shape] << '\t' << counts.primitive_hits[shape] << '\n';
}
#endif
