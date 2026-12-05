#pragma once
#include <wmmintrin.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using U = uint32_t;
using V = uint64_t;
constexpr U m = 30;
constexpr U q = U(1) << m;
constexpr U order = q + 1;
constexpr U mask = q - 1;

void require(bool condition, const char* message) {
    if (!condition) throw std::runtime_error(message);
}

// A carryless product needs at most two folds modulo x^30+x+1.
U mul(U x, U y) {
    auto carryless = _mm_clmulepi64_si128(_mm_cvtsi64_si128(x), _mm_cvtsi64_si128(y), 0);
    V product = _mm_cvtsi128_si64(carryless);
    for (int step = 0; step < 2; ++step) {
        V upper = product >> m;
        product = (product & mask) ^ upper ^ (upper << 1);
    }
    return U(product);
}

U power(U x, U exponent) {
    U value = 1;
    while (exponent) {
        if (exponent & 1) value = mul(x, value);
        x = mul(x, x);
        exponent >>= 1;
    }
    return value;
}

U trace(U x) {
    U result = 0;
    for (U i = 0; i < m; ++i) {
        result ^= x;
        x = mul(x, x);
    }
    return result;
}

struct Model {
    U eta = 0, trace_mask = 0, c = 0;
    V generator = 0;
    std::array<U, m> lhs{}, rhs{};

    Model() {
        // Store binary pivots for lifting y to a solution of x²+x=y.
        for (U i = 0; i < m; ++i) {
            U x = U(1) << i;
            U absolute_trace = trace(x);
            require(absolute_trace <= 1, "bad absolute trace");
            if (absolute_trace) {
                trace_mask |= x;
                if (!eta) eta = x;
            }
            U y = mul(x, x) ^ x;
            while (y) {
                U bit = 31 - __builtin_clz(y);
                if (!lhs[bit]) {
                    lhs[bit] = y;
                    rhs[bit] = x;
                    break;
                }
                y ^= lhs[bit];
                x ^= rhs[bit];
            }
        }
        for (U a = 0; a < q && !generator; ++a) {
            V z = epow(pack(a, 1), q - 1);
            if (epow(z, order / 5) != 1 && epow(z, order / 13) != 1 && epow(z, order / 41) != 1 && epow(z, order / 61) != 1 && epow(z, order / 1321) != 1) {
                require(epow(z, order) == 1, "bad torus candidate");
                generator = z;
            }
        }
        require(generator != 0, "missing torus generator");
        c = generator >> m;
    }

    V pack(U x, U y) const { return V(x) | (V(y) << m); }

    V prod(V x, V y) const {
        U a = x & mask, b = x >> m, c = y & mask, d = y >> m;
        U ac = mul(a, c), bd = mul(b, d);
        return pack(ac ^ mul(eta, bd), mul(a ^ b, c ^ d) ^ ac);
    }

    V epow(V x, V exponent) const {
        V value = 1;
        while (exponent) {
            if (exponent & 1) value = prod(x, value);
            x = prod(x, x);
            exponent >>= 1;
        }
        return value;
    }

    U as_root(U y) const {
        U x = 0;
        while (y) {
            U bit = 31 - __builtin_clz(y);
            require(lhs[bit], "no Artin-Schreier root");
            y ^= lhs[bit];
            x ^= rhs[bit];
        }
        return x;
    }

    V lift(U j) const {
        V z = epow(generator, j);
        V x = epow(z ^ 1, V(q) * q - 2);
        require((x >> m) == 1, "invalid lifted point");
        return x & ~V(1);
    }
};
