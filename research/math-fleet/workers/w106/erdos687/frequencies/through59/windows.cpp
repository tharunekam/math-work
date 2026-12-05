// Count empty starts directly, independently of the code for gaps with unit endpoints.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using Integer = __int128_t;
using Mask = std::uint64_t;
constexpr std::array primes{7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59};
using Classes = std::array<Mask, primes.size()>;

std::string decimal(Integer number) {
    if (number < 0) throw std::logic_error("negative count");
    std::string result;
    do {
        result += char('0' + number % 10);
        number /= 10;
    } while (number);
    std::reverse(result.begin(), result.end());
    return result;
}

struct Profile {
    unsigned prime_count;
    std::array<std::vector<Mask>, primes.size()> rows;
    std::vector<Classes> positions;

    Profile(int cutoff, int length, int r2, int r3, int r5)
        : prime_count(std::upper_bound(primes.begin(), primes.end(), cutoff) - primes.begin()) {
        for (unsigned i = 0; i < prime_count; ++i) rows[i].assign(primes[i], 0);
        for (int n = 1; n <= length; ++n) {
            if (n % 2 == r2 || n % 3 == r3 || n % 5 == r5) continue;
            if (positions.size() >= 63) throw std::length_error("site mask exceeds 63 positions");
            Classes residues{};
            for (unsigned i = 0; i < prime_count; ++i) {
                const int r = n % primes[i];
                residues[i] = Mask{1} << r;
                rows[i][r] |= Mask{1} << positions.size();
            }
            positions.push_back(residues);
        }
    }

    // Each site is either omitted from or added to the forbidden subset.
    Integer inclusion(unsigned next, const Classes &forbidden) const {
        if (next == positions.size()) {
            Integer choices = 1;
            for (unsigned i = 0; i < prime_count; ++i)
                choices *= primes[i] - std::popcount(forbidden[i]);
            return choices;
        }
        Classes joined = forbidden;
        for (unsigned i = 0; i < prime_count; ++i) joined[i] |= positions[next][i];
        return inclusion(next + 1, forbidden) - inclusion(next + 1, joined);
    }

    // All surviving sites have distinct residues for each remaining prime.
    Integer singletons(unsigned free, int sites) const {
        if (sites > std::popcount(free)) return 0;
        std::array<Integer, primes.size() + 1> ways{};
        ways[0] = 1;
        for (unsigned i = 0; i < prime_count; ++i) {
            if (!(free & (1u << i))) continue;
            for (int j = sites; j >= 0; --j) {
                ways[j] *= primes[i] - sites + j;
                if (j > 0) ways[j] += ways[j - 1] * (sites - j + 1);
            }
        }
        return ways[sites];
    }

    Integer split(Mask sites, unsigned free) const {
        const int needed = std::popcount(sites);
        int capacity = 0, largest = 1, fewest = 100;
        unsigned selected = prime_count;
        for (unsigned i = 0; i < prime_count; ++i) {
            if (!(free & (1u << i))) continue;
            int maximum = 0, multiple = 0;
            for (Mask row : rows[i]) {
                const int hits = std::popcount(row & sites);
                maximum = std::max(maximum, hits);
                multiple += hits > 1;
            }
            capacity += maximum;
            if (maximum > 1 && (maximum > largest || (maximum == largest && multiple < fewest))) {
                selected = i;
                largest = maximum;
                fewest = multiple;
            }
        }
        if (capacity < needed) return 0;
        if (selected == prime_count) return singletons(free, needed);
        const int minimum = needed - (capacity - largest);
        const unsigned next = free ^ (1u << selected);
        Integer count = 0;
        unsigned empty = 0;
        for (Mask row : rows[selected]) {
            const Mask hit = row & sites;
            if (std::popcount(hit) < minimum) continue;
            if (hit) count += split(sites & ~hit, next);
            else ++empty;
        }
        if (empty) count += empty * split(sites, next);
        return count;
    }
};

int main() {
    constexpr std::array cutoffs{31, 37, 41, 43, 47, 53, 59};
    constexpr std::array largest_gap{58, 66, 74, 90, 100, 106, 118};
    std::cout << "prime,length,empty_starts\n";
    for (unsigned i = 0; i < cutoffs.size(); ++i) {
        for (int h = 0; h <= largest_gap[i]; h += 2) {
            Integer total = 0;
            for (int r2 = 0; r2 < 2; ++r2) {
                for (int r3 = 0; r3 < 3; ++r3) {
                    for (int r5 = 0; r5 < 5; ++r5) {
                        Profile profile(cutoffs[i], h, r2, r3, r5);
                        if (h <= 68 || (h <= 82 && 5 * h < 4 * largest_gap[i]))
                            total += profile.inclusion(0, Classes{});
                        else
                            total += profile.split((Mask{1} << profile.positions.size()) - 1,
                                                   (1u << profile.prime_count) - 1);
                    }
                }
            }
            std::cout << cutoffs[i] << ',' << h << ',' << decimal(total) << '\n';
        }
    }
}
