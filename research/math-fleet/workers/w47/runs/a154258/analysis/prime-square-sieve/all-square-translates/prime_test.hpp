#pragma once
#include <cstdint>
#include <initializer_list>

using UInt = std::uint64_t;

inline UInt power_mod(UInt a, UInt b, UInt p) {
    UInt result = 1;
    while (b) {
        if (b & 1) result = static_cast<UInt>((__uint128_t)result * a % p);
        b >>= 1;
        if (b) a = static_cast<UInt>((__uint128_t)a * a % p);
    }
    return result;
}

// These bases cover this program's explicit 4e12 upper bound.
// Independently replay the selected witnesses and the negative windows.
inline bool prime(UInt n) {
    for (unsigned q : {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}) {
        if (n % q == 0) return n == q;
    }
    if (n < 2) return false;
    UInt d = n - 1;
    unsigned e = 0;
    while (!(d & 1)) { d >>= 1; ++e; }
    for (UInt a : {2,3,5,7,11,13,17}) {
        UInt x = power_mod(a, d, n);
        if (x == 1 || x == n-1) continue;
        unsigned k = 1;
        for (; k < e; ++k) {
            x = static_cast<UInt>((__uint128_t)x * x % n);
            if (x == n-1) break;
        }
        if (k == e) return false;
    }
    return true;
}

