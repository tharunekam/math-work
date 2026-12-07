// Build with g++ -O3 -std=c++17 smooth_prime_support.cpp -lgmpxx -lgmp -o smooth
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <vector>

using Word = unsigned long;

static void check(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

static bool prime(Word n) {
    if (n < 2) return false;
    for (Word d = 2; d * d <= n; ++d) {
        if (n % d == 0) return false;
    }
    return true;
}

static Word safe_lcm(Word a, Word b) {
    const Word multiplier = b / std::gcd(a, b);
    check(a <= std::numeric_limits<Word>::max() / multiplier, "order overflow");
    return a * multiplier;
}

static mpz_class pow_mod(const mpz_class& a, Word exponent, const mpz_class& modulus) {
    mpz_class value;
    mpz_powm_ui(value.get_mpz_t(), a.get_mpz_t(), exponent, modulus.get_mpz_t());
    return value;
}

static Word small_order(Word a, Word modulus) {
    Word current = a % modulus;
    Word step = 1;
    while (current != 1) {
        current = (a * current) % modulus;
        ++step;
        check(step <= modulus, "nonunit or invalid order");
    }
    return step;
}

struct Power {
    Word value;
    Word binary_order;
    Word decimal_order;
};

struct Prime {
    Word value;
    std::vector<Power> powers;
    uint64_t compatible = 0;
};

struct Stats {
    uint64_t compatible = 0, pseudoprimes = 0, bounded = 0, balanced = 0;
    uint64_t direct = 0, cycle_matches = 0, mersenne_matches = 0;
};

static std::vector<Prime> primes;
static Stats stats;

static void evaluate(const mpz_class& n, Word d, uint64_t support) {
    ++stats.pseudoprimes;
    const mpz_class pred = n - 1;
    const mpz_class succ = n + 1;
    if (mpz_popcount(succ.get_mpz_t()) == 1) ++stats.mersenne_matches;
    mpz_class phi = n;
    while (support) {
        const Word i = __builtin_ctzll(support);
        support &= support - 1;
        const Word p = primes[i].value;
        phi /= p;
        phi *= p - 1;
    }

    std::vector<mpz_class> proposals;
    mpz_class candidate = pred;
    while (mpz_even_p(candidate.get_mpz_t())) {
        candidate /= 2;
        if (candidate < d && 2 * candidate <= phi) proposals.push_back(candidate);
    }
    if (proposals.empty()) return;
    ++stats.bounded;

    Word actual = 0;
    const bool balanced = d % 2 == 0 && pow_mod(2, d / 2, n) == pred;
    if (balanced) {
        ++stats.balanced;
        actual = d / 2;
    } else {
        ++stats.direct;
        mpz_class value = 1;
        for (Word i = 0; i < d; ++i) {
            if (mpz_odd_p(value.get_mpz_t())) ++actual;
            value *= 2;
            if (value >= n) value -= n;
            check(i + 1 == d || value != 1, "early return");
        }
        check(value == 1, "orbit failed to close");
    }
    if (std::find(proposals.begin(), proposals.end(), actual) != proposals.end())
        ++stats.cycle_matches;
    std::cout << n << " " << d << " " << actual << " "
              << (balanced ? "balanced" : "direct") << " proposed";
    for (const auto& value : proposals) std::cout << " " << value;
    std::cout << "\n";
}

static void visit(uint64_t available, uint64_t support, const mpz_class& n, Word d, Word e) {
    while (available) {
        const Word i = __builtin_ctzll(available);
        const uint64_t bit = uint64_t(1) << i;
        available &= available - 1;
        const Prime& p = primes[i];
        for (const Power& power : p.powers) {
            const mpz_class product = n * power.value;
            const Word next_d = safe_lcm(d, power.binary_order);
            const Word next_e = safe_lcm(e, power.decimal_order);
            ++stats.compatible;
            if ((support || power.value != p.value)
                    && mpz_fdiv_ui(product.get_mpz_t(), next_e) == (1 % next_e)) {
                evaluate(product, next_d, support | bit);
            }
            visit(available & p.compatible, support | bit, product, next_d, next_e);
        }
    }
}

int main(int argc, char** argv) {
    static_assert(sizeof(Word) >= 8, "requires 64-bit unsigned long");
    const Word bound = argc == 2 ? std::strtoul(argv[1], nullptr, 10) : 139;
    check(bound >= 3 && bound <= 163, "supported bounds: 3 through 163");
    for (Word p = 3; p <= bound; p += 2) {
        if (!prime(p) || p == 5) continue;
        Prime row{p, {}};
        Word power = p;
        while (true) {
            row.powers.push_back({power, small_order(2, power), small_order(10, power)});
            check(row.powers.back().decimal_order == row.powers.front().decimal_order,
                  "unexpected growth of decimal order");
            const mpz_class next = mpz_class(power) * p;
            if (pow_mod(10, p - 1, next) != 1) break;
            check(next.fits_ulong_p(), "prime power too large");
            power = next.get_ui();
        }
        primes.push_back(row);
    }
    check(primes.size() < 64, "too many primes for support mask");
    for (size_t i = 0; i < primes.size(); ++i) {
        for (size_t j = i + 1; j < primes.size(); ++j) {
            if (primes[i].powers[0].decimal_order % primes[j].value != 0
                    && primes[j].powers[0].decimal_order % primes[i].value != 0)
                primes[i].compatible |= uint64_t(1) << j;
        }
    }
    std::cout << "bound " << bound << " eligible_primes " << primes.size() << "\n";
    std::cout << "n order odd_count method proposed_counts\n";
    visit((uint64_t(1) << primes.size()) - 1, 0, 1, 1, 1);
    std::cout << "compatible " << stats.compatible << " decimal_composites " << stats.pseudoprimes
              << " count_bound " << stats.bounded << " balanced " << stats.balanced
              << " direct " << stats.direct << " cycle_matches " << stats.cycle_matches
              << " mersenne_matches " << stats.mersenne_matches << "\n";
    return stats.cycle_matches || stats.mersenne_matches;
}

