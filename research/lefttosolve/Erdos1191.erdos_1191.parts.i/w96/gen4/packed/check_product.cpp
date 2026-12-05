#include <gmpxx.h>
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <iostream>
#include <limits>
#include <vector>

// Check the positive half of a single packed autocorrelation.
int main() {
    std::vector<unsigned long> marks;
    unsigned long mark;
    while (std::cin >> mark) marks.push_back(mark);
    if (!std::cin.eof() || marks.empty() || !std::is_sorted(marks.begin(), marks.end()) ||
        std::adjacent_find(marks.begin(), marks.end()) != marks.end()) return 2;
    const unsigned long maximum = marks.back();
    unsigned long width = 1;
    while (width < std::numeric_limits<unsigned long>::digits &&
           (1UL << width) <= marks.size()) ++width;
    if (width >= std::numeric_limits<unsigned long>::digits ||
        maximum >= std::numeric_limits<unsigned long>::max() / (4 * width)) return 2;

    mpz_class forward, reverse;
    for (auto x : marks) {
        mpz_setbit(forward.get_mpz_t(), width * x);
        mpz_setbit(reverse.get_mpz_t(), width * (maximum - x));
    }
    mpz_class positive = forward * reverse;
    mpz_fdiv_q_2exp(positive.get_mpz_t(), positive.get_mpz_t(), width * (maximum + 1));
    mpz_class mask = 1;
    for (unsigned long slots = 1; slots < maximum; slots *= 2) {
        mask |= mask << (width * slots);
    }
    mpz_class invalid = positive ^ (positive & mask);
    if (invalid != 0) {
        const auto gap = 1 + mpz_scan1(invalid.get_mpz_t(), 0) / width;
        std::cout << "repeated positive gap " << gap << '\n';
        return 1;
    }
    std::cout << "marks=" << marks.size() << " width=" << width << " max=" << maximum
              << " distinct_positive_gaps=" << mpz_popcount(positive.get_mpz_t()) << '\n';
    return 0;
}
