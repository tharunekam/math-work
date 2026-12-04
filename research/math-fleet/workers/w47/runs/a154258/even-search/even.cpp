// Adapted from the w09 odd-input sieve (commit 998114cb5f685b65ee0d76b2f8aba8d8dd9ec030).
#include <algorithm>
#include <bit>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using U = std::uint64_t;
using Clock = std::chrono::steady_clock;
using std::vector;

static double seconds(Clock::time_point begin) {
    return std::chrono::duration<double>(Clock::now() - begin).count();
}

// Bit i stores whether 2*i+1 is an odd prime. Keep one zero sentinel for slice reads.
static vector<U> prime_table(U limit) {
    const U count = (limit + 1) / 2;
    vector<U> bits((count + 63) / 64 + 1);
    vector<U> trial_primes;
    for (U p = 3; p <= limit / p; p += 2) {
        bool prime = true;
        for (U q : trial_primes) {
            if (q > p / q) break;
            if (p % q == 0) { prime = false; break; }
        }
        if (prime) trial_primes.push_back(p);
    }
    constexpr U segment_bits = 1ULL << 18;
    for (U start = 0; start < count; start += segment_bits) {
        const U stop = std::min(count, start + segment_bits);
        std::fill(bits.begin() + start / 64, bits.begin() + (stop + 63) / 64, ~U(0));
        for (U p : trial_primes) {
            U first = (p * p - 1) / 2;
            if (first >= stop) break;
            if (first < start) first += ((start - first + p - 1) / p) * p;
            for (U i = first; i < stop; i += p) bits[i / 64] &= ~(U(1) << (i % 64));
        }
    }
    bits[0] &= ~U(1); // one is not prime
    if (count % 64) bits[count / 64] &= (U(1) << (count % 64)) - 1;
    return bits;
}

static vector<U> half_offsets(U limit, U &pair_count, bool linear_odd) {
    // The recurrence starts at F_2=1, F_3=2, so the value 1 appears once.
    vector<U> fibs;
    for (U a = 1, b = 2; a <= limit; ) {
        fibs.push_back(a);
        const U next = a + b;
        a = b;
        b = next;
    }
    vector<U> offsets;
    for (U t : fibs) {
        if (t > (limit - 3) / t) break;
        for (U s : fibs) {
            if (s > limit - 3 - t*t) break;
            if ((s % 2 == 1) != linear_odd || (t % 2 == 1) == linear_odd) continue;
            offsets.push_back((s + t*t + 1) / 2);
        }
    }
    pair_count = offsets.size();
    std::sort(offsets.begin(), offsets.end());
    offsets.erase(std::unique(offsets.begin(), offsets.end()), offsets.end());
    return offsets;
}

static U prime_slice(const vector<U> &primes, U base, U offset) {
    // Output bit j is prime_bit[base+j-offset], with negative indices zero.
    if (base < offset) {
        const U skip = offset - base;
        return skip < 64 ? primes[0] << skip : 0;
    }
    const U start = base - offset;
    const U shift = start % 64;
    U result = primes[start / 64] >> shift;
    if (shift) result |= primes[start / 64 + 1] << (64 - shift);
    return result;
}

int main(int argc, char **argv) {
    if (argc < 4 || argc > 5) return 2;
    const U low = std::stoull(argv[1]);
    const U high = std::stoull(argv[2]);
    const std::string orientation = argv[3];
    if (orientation != "linear-odd" && orientation != "square-odd") return 2;
    const bool detail = argc == 5 && std::string(argv[4]) == "--detail";
    if (low < 5 || high < low || high > 10000000000ULL || (argc == 5 && !detail)) return 2;
    const U first = low + (low % 2);
    const U end = high / 2 + 1;
    const U begin = first / 2;
    const auto start = Clock::now();
    const auto primes = prime_table(high);
    const double sieve_seconds = seconds(start);
    U prime_count = 0;
    for (U word : primes) prime_count += std::popcount(word);
    U pairs = 0;
    const auto offsets = half_offsets(high, pairs, orientation == "linear-odd");
    U uncovered = 0, covered = 0, max_rank = 0, last_rank_n = 0, slices = 0;
    for (U base = begin; base < end; base += 64) {
        const U width = std::min<U>(64, end - base);
        U alive = width == 64 ? ~U(0) : (U(1) << width) - 1;
        for (U rank = 0; rank < offsets.size() && alive; ++rank) {
            const U offset = offsets[rank];
            if (offset >= base + width) break;
            const U hit = alive & prime_slice(primes, base, offset);
            ++slices;
            alive &= ~hit;
            covered += std::popcount(hit);
            if (hit && rank + 1 > max_rank) {
                max_rank = rank + 1;
                last_rank_n = 2*(base + std::countr_zero(hit));
            }
            if (detail) {
                for (U hits = hit; hits; hits &= hits-1) {
                    const U n = 2*(base + std::countr_zero(hits));
                    std::cout << "witness " << n << ' ' << (2*offset-1) << ' ' << (n+1-2*offset) << '\n';
                }
            }
        }
        for (U remain = alive; remain; remain &= remain - 1) {
            const U n = 2*(base + std::countr_zero(remain));
            std::cout << "UNCOVERED " << n << std::endl;
            ++uncovered;
        }
    }
    std::cout << "low=" << low << " high=" << high << " orientation=" << orientation << " even_count=" << end-begin
        << " covered=" << covered << " uncovered=" << uncovered << " admissible_pairs_at_upper=" << pairs
        << " distinct_offsets_at_upper=" << offsets.size() << " odd_primes_through_upper=" << prime_count
        << " max_first_offset_rank=" << max_rank << " sample_attaining_max_rank=" << last_rank_n
        << " scanned_word_slices=" << slices << " sieve_seconds=" << sieve_seconds
        << " total_seconds=" << seconds(start) << '\n';
    return covered + uncovered == end-begin ? 0 : 3;
}
