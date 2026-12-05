#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using N = std::uint64_t;

constexpr N prefix_power = 10000000000000000ULL;
constexpr N weight_scale = 1853020188851841ULL;
constexpr N cofactor_limit = 1000000000ULL;

std::array<N, 10000> padded_digits;
std::array<N, 10000> leading_digits;

N weight(N n) {
    N value = 1;
    while (n >= 10000) {
        value *= padded_digits[n % 10000];
        if (value == 0) return 0;
        n /= 10000;
    }
    return value * leading_digits[n];
}

int main() {
    for (N n = 0; n < 10000; ++n) {
        N x = n, product = 1;
        while (x) {
            product *= x % 10;
            x /= 10;
        }
        leading_digits[n] = product;
        padded_digits[n] = n >= 1000 ? product : 0;
    }

    std::vector<bool> smooth(cofactor_limit, false);
    N high_twos = 0, fives = 0, mixed = 0, twos_above_16 = 0;
    for (N two = 1; two < cofactor_limit; two *= 2) {
        for (N five = 1; two * five < cofactor_limit; five *= 5) {
            N q = two * five;
            smooth[q] = true;
            N cap = weight((prefix_power - 1) / q);
            if (five == 1 && two >= 4) high_twos += cap;
            if (five == 1 && two > 16) twos_above_16 += cap;
            if (two == 1 && five >= 5) fives += cap;
            if (two >= 2 && five >= 5) mixed += cap;
        }
    }

    N nonsmooth_prefix = 0, short_prefix = 0;
    for (N q = 1; q < cofactor_limit; ++q) {
        if (smooth[q]) continue;
        N cap = weight((prefix_power - 1) / q);
        nonsmooth_prefix += cap;
        if (q < 1500000) short_prefix += cap;
    }
    assert(nonsmooth_prefix == 117455062328815ULL);
    assert(short_prefix == 18283741930845ULL);
    N half_cap = weight((prefix_power - 1) / 2);
    assert(9 * half_cap == 4 * weight_scale);
    assert(3000 * (nonsmooth_prefix + half_cap + high_twos + fives + mixed) <
           3757 * weight_scale);
    assert(3000 * (nonsmooth_prefix + weight_scale + fives) < 3757 * weight_scale);
    assert(3000 * (nonsmooth_prefix + 88 * (weight_scale / 81)) < 3757 * weight_scale);
    assert(3000 * (nonsmooth_prefix + 86 * (weight_scale / 81) + high_twos) <
           3757 * weight_scale);

    // A stronger cap for the optional compressed certificate. The denominator
    // multiplies the initial 16-digit weight scale by the two-digit suffix scale.
    N max_low = 0;
    for (N r = 0; r < 1600; r += 4) {
        if (r % 5 == 0) continue;
        N suffix_sum = 0;
        for (N q : {1, 2, 4, 8, 16}) {
            if (r % q) continue;
            N tail = (r / q) % 100;
            N tail_weight = (tail / 10) * (tail % 10);
            suffix_sum += weight((prefix_power - 1) / q) * tail_weight;
        }
        if (suffix_sum > max_low) max_low = suffix_sum;
    }
    assert(max_low == 94 * weight_scale);
    std::cout << "width-16 scale " << weight_scale << "\n"
              << "nonsmooth " << nonsmooth_prefix << "\n"
              << "nonsmooth below 1500000 " << short_prefix << "\n"
              << "higher powers of two " << high_twos << "\n"
              << "powers of two above 16 " << twos_above_16 << "\n"
              << "powers of five " << fives << "\n"
              << "mixed powers " << mixed << "\n"
              << "maximum low suffix numerator " << max_low << "\n";
}
