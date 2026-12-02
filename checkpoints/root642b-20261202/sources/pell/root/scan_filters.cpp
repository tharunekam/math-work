#include <algorithm>
#include <chrono>
#include <cstdint>
#include <iostream>
#include <set>
#include <string>
#include <vector>

// A search filter, never an assertion that a Fermat probable prime is prime.
// A returned candidate has to pass an independent, complete exact verifier.
using U = std::uint64_t;
using W = __uint128_t;

static U mulmod(U a, U b, U m) { return U(W(a) * b % m); }
static U powmod(U a, U b, U m) {
    U z = 1;
    while (b) {
        if (b & 1) z = mulmod(z, a, m);
        b >>= 1;
        if (b) a = mulmod(a, a, m);
    }
    return z;
}

int main() {
    U lower, upper;
    std::size_t count;
    if (!(std::cin >> lower >> upper >> count) || lower <= 5 || lower > upper) return 2;
    std::vector<U> small;
    for (U p = 3; p <= 997; p += 2) {
        bool prime = true;
        for (U d = 3; d * d <= p; d += 2) if (p % d == 0) { prime = false; break; }
        if (prime) small.push_back(p);
    }
    auto start = std::chrono::steady_clock::now();
    U tested = 0, powers = 0, trials = 0, complete = 0;
    bool found = false;
    U answer = 0;
    std::size_t answer_pattern = 0;
    for (std::size_t index = 0; index < count; ++index) {
        U residue, modulus;
        std::size_t shift_count, exceptional_count;
        if (!(std::cin >> residue >> modulus >> shift_count >> exceptional_count) || modulus == 0 || residue >= modulus) return 3;
        std::vector<U> shifts(shift_count);
        for (U &x : shifts) if (!(std::cin >> x)) return 4;
        std::set<U> exceptional;
        for (std::size_t j = 0; j < exceptional_count; ++j) {
            U x; if (!(std::cin >> x)) return 5;
            exceptional.insert(x);
        }
        W first = residue;
        if (first < lower) first += ((W(lower) - first + modulus - 1) / modulus) * modulus;
        for (W wide = first; wide <= upper; wide += modulus) {
            U n = U(wide);
            ++tested;
            if (exceptional.count(n)) continue;
            bool possible_representation = false;
            for (U shift : shifts) {
                if (shift > n || n - shift < 3) continue;
                U q = n - shift;
                if (!(q & 1)) return 6;
                bool small_factor = false;
                for (U p : small) {
                    ++trials;
                    if (q == p) { possible_representation = true; break; }
                    if (q % p == 0) { small_factor = true; break; }
                }
                if (possible_representation) break;
                if (small_factor) continue;
                ++powers;
                if (powmod(2, q - 1, q) == 1) {
                    possible_representation = true;
                    break;
                }
            }
            if (!possible_representation) {
                found = true; answer = n; answer_pattern = index;
                break;
            }
        }
        if (found) break;
        ++complete;
    }
    double elapsed = std::chrono::duration<double>(std::chrono::steady_clock::now() - start).count();
    std::cout << "{\"status\":\"" << (found ? "CANDIDATE_REQUIRES_INDEPENDENT_VERIFICATION" : "NO_CANDIDATE_IN_HEURISTIC_FILTER_SEARCH")
              << "\",\"candidate_n\":\"" << answer << "\",\"candidate_pattern\":" << answer_pattern
              << ",\"tested_progression_values\":" << tested << ",\"complete_patterns\":" << complete
              << ",\"fermat_powers\":" << powers << ",\"trial_divisions\":" << trials
              << ",\"elapsed_seconds\":" << elapsed << ",\"proof_of_conjecture\":false}\n";
}
