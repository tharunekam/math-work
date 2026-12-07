#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Number = std::uint64_t;
constexpr unsigned maxRoot = 2'000'000;

Number multiplyMod(Number a, Number b, Number modulus) {
    return static_cast<unsigned __int128>(a) * b % modulus;
}

Number powerMod(Number base, Number exp, Number modulus) {
    Number result = 1;
    while (exp > 0) {
        if (exp % 2 == 1) result = multiplyMod(result, base, modulus);
        base = multiplyMod(base, base, modulus);
        exp /= 2;
    }
    return result;
}

bool isPrime(Number n) {
    if (n < 2) return false;
    for (Number p : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47}) {
        if (n % p == 0) return n == p;
    }
    // The seven bases below are deterministic throughout the range of this computation.
    assert(n < 341'550'071'728'321ULL);
    Number oddPart = n - 1;
    unsigned twos = 0;
    while (oddPart % 2 == 0) {
        oddPart /= 2;
        ++twos;
    }
    for (Number a : {2, 3, 5, 7, 11, 13, 17}) {
        Number x = powerMod(a, oddPart, n);
        if (x == 1 || x == n - 1) continue;
        bool reachedMinusOne = false;
        for (unsigned j = 1; j < twos; ++j) {
            x = multiplyMod(x, x, n);
            if (x == n - 1) {
                reachedMinusOne = true;
                break;
            }
        }
        if (!reachedMinusOne) return false;
    }
    return true;
}

struct Shift {
    unsigned height;
    unsigned i;
    unsigned j;
    Number value;
};

int main() {
    std::vector<bool> composite(maxRoot + 1, false);
    for (unsigned q = 2; q * q <= maxRoot; ++q) {
        if (!composite[q]) {
            for (unsigned n = q * q; n <= maxRoot; n += q) composite[n] = true;
        }
    }
    std::vector<Number> fib = {0, 1};
    constexpr Number maxInput = Number(maxRoot) * maxRoot + 2;
    while (fib.back() <= maxInput) fib.push_back(fib.back() + fib[fib.size() - 2]);

    // All examined inputs and prime summands are odd. Eligibility therefore forces
    // both Fibonacci values to be odd. Both indices start at 2.
    std::vector<Shift> shifts;
    for (unsigned i = 2; i < fib.size(); ++i) {
        for (unsigned j = 2; j < fib.size() && fib[j] <= maxRoot; ++j) {
            if (fib[i] % 2 == 1 && fib[j] % 2 == 1) {
                shifts.push_back({std::min(i, j), i, j, fib[i] + fib[j] * fib[j]});
            }
        }
    }
    std::sort(shifts.begin(), shifts.end(), [](const Shift &a, const Shift &b) {
        if (a.height != b.height) return a.height < b.height;
        if (a.value != b.value) return a.value < b.value;
        if (a.i != b.i) return a.i < b.i;
        return a.j < b.j;
    });

    std::array<unsigned, 65> counts{};
    unsigned roots = 0;
    for (unsigned m = 23; m <= maxRoot; ++m) {
        if (composite[m]) continue;
        ++roots;
        Number n = Number(m) * m + 2;
        auto witness = std::find_if(shifts.begin(), shifts.end(), [n](const Shift &s) {
            return s.value < n && isPrime(n - s.value);
        });
        if (witness == shifts.end()) {
            std::cerr << "No representation at root " << m << '\n';
            return 1;
        }
        ++counts.at(witness->height);
        if (witness->height >= 5) {
            std::cout << "root " << m << " min-index " << witness->height
                      << " p " << n - witness->value << " i " << witness->i
                      << " j " << witness->j << '\n';
        }
    }
    std::cout << "prime roots " << roots << '\n';
    for (unsigned k = 0; k < counts.size(); ++k) {
        if (counts[k] > 0) std::cout << "min-index " << k << " count " << counts[k] << '\n';
    }
}
