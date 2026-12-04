#pragma once

#include <algorithm>
#include <cmath>
#include <cstdint>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

namespace totient {

using U64 = std::uint64_t;
using U128 = __uint128_t;
constexpr U128 max128 = ~U128{0};
constexpr U64 max32 = std::numeric_limits<std::uint32_t>::max();

inline std::string decimal(U128 value) {
    std::string result;
    do {
        result.push_back(static_cast<char>('0' + value % 10));
        value /= 10;
    } while (value != 0);
    std::reverse(result.begin(), result.end());
    return result;
}

// A product of two 64-bit factors always fits. If it still fits in 64 bits,
// multiplication by the third factor is guaranteed to fit in 128 bits too.
inline U128 exact_product(U64 a, U64 b, U64 c, U64 denominator) {
    if (denominator == 0) {
        throw std::domain_error("zero denominator");
    }
    if (a == 0 || b == 0 || c == 0) {
        return 0;
    }
    U128 first_two = U128{a} * b;
    if (first_two > std::numeric_limits<U64>::max() && first_two > max128 / c) {
        for (U64* factor : {&a, &b, &c}) {
            const U64 divisor = std::gcd(*factor, denominator);
            *factor /= divisor;
            denominator /= divisor;
        }
        if (denominator != 1) {
            throw std::domain_error("nonintegral quotient");
        }
        first_two = U128{a} * b;
        if (first_two > max128 / c) {
            throw std::overflow_error("quotient exceeds unsigned 128-bit range");
        }
        return first_two * c;
    }
    const U128 product = first_two * c;
    if (denominator == 1) {
        return product;
    }
    const U128 quotient = product / denominator;
    if (quotient * denominator != product) {
        throw std::domain_error("nonintegral quotient");
    }
    return quotient;
}

inline U64 integer_sqrt(U64 value) {
    U64 root = static_cast<U64>(std::sqrt(static_cast<long double>(value)));
    while (root != 0 && root > value / root) {
        --root;
    }
    while (root < max32 && root + 1 <= value / (root + 1)) {
        ++root;
    }
    return root;
}

inline std::vector<std::uint32_t> primes_to(U64 limit) {
    if (limit > max32) {
        throw std::invalid_argument("prime limit exceeds 32-bit range");
    }
    std::vector<bool> composite(static_cast<std::size_t>(limit) + 1, false);
    std::vector<std::uint32_t> primes;
    for (U64 p = 2; p <= limit; ++p) {
        if (composite[p]) {
            continue;
        }
        primes.push_back(static_cast<std::uint32_t>(p));
        if (p * p <= limit) {
            for (U64 multiple = p * p; multiple <= limit; multiple += p) {
                composite[multiple] = true;
            }
        }
    }
    return primes;
}

// Sieve [first,last]. Remove every prime <= sqrt(segment end) from each
// residual. Any residual exceeding one is then the last distinct prime factor.
template <class Word, class Emit>
void segmented(U64 first, U64 last, std::size_t block_size, Emit emit) {
    if (first > last || block_size == 0 || block_size > max32 ||
        last > std::numeric_limits<Word>::max()) {
        throw std::invalid_argument("invalid segmented sieve range or capacity");
    }
    if (first == 0) {
        emit(0, 0);
        if (last == 0) {
            return;
        }
        first = 1;
    }
    const auto primes = primes_to(integer_sqrt(last));
    const std::size_t capacity =
        static_cast<std::size_t>(std::min<U64>(block_size, last - first + 1));
    std::vector<Word> residual(capacity), phi(capacity);
    for (U64 low = first;;) {
        const std::size_t size =
            static_cast<std::size_t>(std::min<U64>(capacity, last - low + 1));
        const U64 high = low + (size - 1);
        for (std::size_t i = 0; i < size; ++i) {
            residual[i] = phi[i] = static_cast<Word>(low + i);
        }
        for (std::uint32_t p : primes) {
            if (U64{p} * p > high) {
                break;
            }
            const U64 rem = low % p;
            const U64 offset = rem == 0 ? 0 : p - rem;
            for (U64 i = offset; i < size; i += p) {
                phi[i] -= phi[i] / p;
                Word x = residual[i] / p;
                while (x % p == 0) {
                    x /= p;
                }
                residual[i] = x;
            }
        }
        for (std::size_t i = 0; i < size; ++i) {
            if (residual[i] > 1) {
                phi[i] -= phi[i] / residual[i];
            }
            emit(low + i, phi[i]);
        }
        if (high == last) {
            return;
        }
        low = high + 1;
    }
}

// Linear sieve of the prefix through last, emitting only [first,last].
// Each composite i*p is generated once, with p its least prime factor.
template <class Emit>
void dense(U64 first, U64 last, Emit emit) {
    if (first > last || last > max32) {
        throw std::invalid_argument("dense sieve requires final phi index below 2^32");
    }
    std::vector<std::uint32_t> phi(static_cast<std::size_t>(last) + 1, 0);
    std::vector<std::uint32_t> primes;
    if (last >= 1) {
        phi[1] = 1;
    }
    for (U64 i = 0; i <= last; ++i) {
        if (i >= 2) {
            if (phi[i] == 0) {
                primes.push_back(static_cast<std::uint32_t>(i));
                phi[i] = static_cast<std::uint32_t>(i - 1);
            }
            for (std::uint32_t p : primes) {
                const U64 multiple = i * p;
                if (multiple > last) {
                    break;
                }
                const bool divides = i % p == 0;
                phi[multiple] = phi[i] * (divides ? p : p - 1);
                if (divides) {
                    break;
                }
            }
        }
        if (i >= first) {
            emit(i, phi[i]);
        }
    }
}

}  // namespace totient
