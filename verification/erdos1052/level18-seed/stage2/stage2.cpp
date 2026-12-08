// Pollard p-1 stage two for the odd part of 53^(2^18)+1.
// Build: c++ -std=c++17 -O3 -Wall -Wextra -Werror stage2.cpp -lgmpxx -lgmp -o stage2
#include <gmpxx.h>
#include <cstddef>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

constexpr unsigned B1 = 4096, B2 = 16384, batch_size = 64;

struct TestPlan {
    mpz_class exponent = mpz_class(1) << 64;
    std::vector<unsigned> primes;
    TestPlan() {
        std::vector<bool> composite(B2 + 1);
        for (unsigned p = 3; p <= B2; p += 2) {
            if (composite[p]) continue;
            if (p <= B2 / p) {
                for (unsigned j = p*p; j <= B2; j += 2*p) composite[j] = true;
            }
            if (p > B1) {
                primes.push_back(p);
            } else {
                unsigned power = p;
                while (power <= B1 / p) power *= p;
                exponent *= power;
            }
        }
        if (primes.size() != 1336 || primes.front() != 4099 || primes.back() != 16381 ||
            mpz_sizeinbase(exponent.get_mpz_t(), 2) != 5977)
            throw std::runtime_error("unexpected exponent or prime list");
    }
};

mpz_class gcd(const mpz_class& a, const mpz_class& b) {
    mpz_class g;
    mpz_gcd(g.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return g;
}

mpz_class power(const mpz_class& a, unsigned q, const mpz_class& n) {
    mpz_class y;
    mpz_powm_ui(y.get_mpz_t(), a.get_mpz_t(), q, n.get_mpz_t());
    return y;
}

struct Result {
    mpz_class divisor = 1;
    unsigned q = 0;
    std::size_t checked = 0;
    std::size_t whole_terms = 0;
    bool saw_whole_batch = false;
};

Result run(const TestPlan& plan, const mpz_class& n, bool full) {
    mpz_class base = 2, x;
    mpz_powm(x.get_mpz_t(), base.get_mpz_t(), plan.exponent.get_mpz_t(), n.get_mpz_t());
    if (gcd(x - 1, n) != 1) throw std::runtime_error("stage-one gcd differs from one");
    if (full) {
        const auto residue = mpz_fdiv_ui(x.get_mpz_t(), 1000000007);
        if (residue != 347514309) throw std::runtime_error("stage-one fingerprint mismatch");
        std::cout << "stage1_gcd=1 residue_mod_1000000007=" << residue << std::endl;
    }
    std::map<unsigned, mpz_class> steps;
    Result result;
    mpz_class y = power(x, plan.primes.front(), n);
    mpz_class product = 1;
    std::size_t begin = 0;
    for (std::size_t i = 0; i < plan.primes.size(); ++i) {
        if (i > 0) {
            const auto gap = plan.primes[i] - plan.primes[i-1];
            auto pos = steps.find(gap);
            if (pos == steps.end()) pos = steps.emplace(gap, power(x, gap, n)).first;
            y = y * pos->second % n;
        }
        product = product * (y - 1) % n;
        if (i + 1 - begin != batch_size && i + 1 != plan.primes.size()) continue;
        const mpz_class g = gcd(product, n);
        result.checked = i + 1;
        if (full)
            std::cout << "checked=" << result.checked << " last_q=" << plan.primes[i]
                      << " batch_gcd=" << (g == 1 ? "1" : g == n ? "whole" : "proper") << std::endl;
        if (g != 1) {
            result.saw_whole_batch |= (g == n);
            // Isolate individual witnesses, including when distinct hits saturate the batch.
            for (std::size_t j = begin; j <= i; ++j) {
                const auto q = plan.primes[j];
                const mpz_class d = gcd(power(x, q, n) - 1, n);
                if (d == n) { ++result.whole_terms; continue; }
                if (d > 1) {
                    if (n % d != 0) throw std::runtime_error("invalid candidate");
                    result.divisor = d;
                    result.q = q;
                    return result;
                }
            }
            if (g != n) throw std::runtime_error("nontrivial batch did not reproduce");
        }
        product = 1;
        begin = i+1;
    }
    return result;
}

int main(int argc, char** argv) {
    TestPlan plan;
    if (argc == 2 && std::string(argv[1]) == "--self-test") {
        const auto hit = run(plan, mpz_class(8423) * 32843, false);
        const auto split = run(plan, mpz_class(8423) * 8543, false);
        const auto miss = run(plan, mpz_class(32843) * 32987, false);
        const auto whole = run(plan, 8423, false);
        if (hit.divisor != 8423 || hit.q != 4211 || hit.saw_whole_batch ||
            split.divisor != 8423 || split.q != 4211 || !split.saw_whole_batch ||
            miss.divisor != 1 || miss.checked != 1336 || miss.saw_whole_batch ||
            whole.divisor != 1 || whole.whole_terms != 1 || !whole.saw_whole_batch)
            throw std::runtime_error("self-test failed");
        std::cout << "self-test ok: proper factor 8423 at q=4211; saturated batch split; "
                     "1336-prime miss; whole-modulus term recognized\n";
        return 0;
    }
    if (argc != 1) { std::cerr << "usage: stage2 [--self-test]\n"; return 2; }
    mpz_class n;
    mpz_ui_pow_ui(n.get_mpz_t(), 53, 262144);
    n = (n + 1) / 2;
    std::cout << "base=2 B1=" << B1 << " B2=" << B2 << " candidate_primes="
              << plan.primes.size() << " N_bits=" << mpz_sizeinbase(n.get_mpz_t(),2) << std::endl;
    const auto res = run(plan, n, true);
    if (res.divisor != 1) {
        std::cout << "factor=" << res.divisor << " q=" << res.q << '\n';
    } else if (res.whole_terms) {
        std::cout << "no_proper_factor whole_modulus_terms=" << res.whole_terms << '\n';
    } else {
        std::cout << "all_batch_gcds_one checked=" << res.checked << '\n';
    }
}
