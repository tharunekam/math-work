// Check both sides of the 59-primorial gap with Boolean masks.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <utility>
#include <vector>

using Mask = std::uint64_t;
constexpr std::array primes{7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59};
constexpr unsigned all_primes = (1u << primes.size()) - 1;

struct Search {
    std::array<std::vector<Mask>, primes.size()> classes;
    std::uint64_t calls = 0;

    bool can_cover(Mask sites, unsigned remaining, int reserved) {
        ++calls;
        int count = std::popcount(sites);
        if (count <= std::popcount(remaining) + reserved) return true;

        int capacity = reserved;
        unsigned active = remaining;
        unsigned best_prime = 0;
        int best_class_size = 0;
        std::vector<Mask> branches;
        for (unsigned i = 0; i < primes.size(); ++i) {
            unsigned bit = 1u << i;
            if (!(remaining & bit)) continue;
            int largest = 1;
            std::vector<Mask> choices;
            for (Mask row : classes[i]) {
                Mask hit = row & sites;
                int size = std::popcount(hit);
                if (size > 1) {
                    largest = std::max(largest, size);
                    choices.push_back(hit);
                }
            }
            capacity += largest;
            if (choices.empty()) {
                active &= ~bit;
                ++reserved;
            } else if (largest > best_class_size ||
                       (largest == best_class_size && choices.size() < branches.size())) {
                best_class_size = largest;
                best_prime = bit;
                branches = std::move(choices);
            }
        }
        if (capacity < count) return false;
        if (!best_prime) return count <= reserved;
        active &= ~best_prime;
        for (Mask hit : branches) {
            if (can_cover(sites & ~hit, active, reserved)) return true;
        }
        // A free prime can always cover any one remaining site. Its residue
        // can be chosen at the end, after all choices covering multiple sites.
        return can_cover(sites, active, reserved + 1);
    }

    bool profile(int length, int r2, int r3, int r5) {
        for (unsigned i = 0; i < primes.size(); ++i) classes[i].assign(primes[i], 0);
        unsigned sites = 0;
        for (int n = 1; n <= length; ++n) {
            if (n % 2 == r2 || n % 3 == r3 || n % 5 == r5) continue;
            if (sites + 1 >= std::numeric_limits<Mask>::digits) throw std::length_error("site mask too small");
            for (unsigned i = 0; i < primes.size(); ++i) classes[i][n % primes[i]] |= Mask{1} << sites;
            ++sites;
        }
        return can_cover((Mask{1} << sites) - 1, all_primes, 0);
    }
};

int main() {
    Search lower;
    if (!lower.profile(117, 1, 2, 2)) return 1;
    std::cout << "Found a length-117 cover in " << lower.calls << " nodes.\n";
    std::uint64_t total = 0;
    for (int r2 = 0; r2 < 2; ++r2) {
        for (int r3 = 0; r3 < 3; ++r3) {
            for (int r5 = 0; r5 < 5; ++r5) {
                Search search;
                if (search.profile(118, r2, r3, r5)) return 1;
                total += search.calls;
            }
        }
    }
    std::cout << "All 30 profiles excluded at length 118 in " << total << " nodes.\n";
}
