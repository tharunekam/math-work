// Exact bounded search for both orders of p^4 q^9 r^2. See analysis.md.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
#include <gmpxx.h>

using Big = mpz_class;
using i64 = std::int64_t;
using wide = __int128_t;

wide power(i64 x, unsigned exponent) {
    wide result = 1;
    for (unsigned i = 0; i < exponent; ++i) result *= x;
    return result;
}

struct Counts {
    i64 large_pairs = 0;
    i64 small_triples = 0;
    i64 small_coupled = 0;
    i64 roots = 0;
};

void exact_test(i64 p, i64 q, i64 n_plus, i64 small_r, Counts& counts) {
    const i64 k = n_plus - 1;
    const Big P = Big(p) * p * p * p;
    Big Q = 1;
    for (int j = 0; j < 9; ++j) Q *= q;
    const Big F = (P * p - 1) / (p - 1);
    const Big S = (Q * q - 1) / (q - 1);
    const Big K = k * F * S;
    const Big L = n_plus * P * Q - K;
    if (L <= 0) return;
    const Big quotient = K / L;
    const Big remainder = K - quotient * L;
    if (remainder * (quotient + 2) != L + k - 1) return;
    const Big r = quotient + 1;
    if (r <= std::max(p, q)) return;
    if (small_r ? r != small_r : r <= Big(q) * q) return;
    if (k * F * S * (r*r + r + 1) != n_plus * P * Q * r*r + k - 1)
        throw std::logic_error("quotient criterion mismatch");
    ++counts.roots;
    std::cout << "integer completion k=" << k << " p=" << p << " q=" << q << " r=" << r << '\n';
}

int main(int argc, char** argv) {
    if (argc != 2) throw std::invalid_argument("supply an inclusive bound in [13,100000]");
    const i64 limit = std::stoll(argv[1]);
    if (limit < 13 || limit > 100000) throw std::invalid_argument("bound outside [13,100000]");
    // In either order the larger initial prime b satisfies 3*b^3 < 4*a^4.
    i64 max_b = 0;
    while (3*power(max_b+1,3) < 4*power(limit,4)) ++max_b;
    std::vector<bool> prime(max_b+1, true);
    prime[0] = prime[1] = false;
    for (i64 i = 2; i*i <= max_b; ++i)
        if (prime[i]) for (i64 j = i*i; j <= max_b; j+=i) prime[j] = false;
    std::vector<i64> primes;
    for (i64 i=2; i<=max_b; ++i) if (prime[i]) primes.push_back(i);
    Counts middle, smallest;
    for (i64 a : primes) {
        if (a > limit) break;
        if (a <= 3) continue;
        for (i64 N=4; N<a; N+=2) {
            const i64 h=a-N, A=N*(a-1), b=A/h+1;
            if (b<=a || b>max_b || A%h==0 || !prime[b]) continue;
            if (b%12==1 && power(b,4)<power(a,5)) {
                ++middle.large_pairs;
                exact_test(a,b,N,0,middle);
            }
            if (a%12==1 && 3*power(b,3)<4*power(a,4)) {
                ++smallest.large_pairs;
                exact_test(b,a,N,0,smallest);
            }
        }
        if (a%12!=1) continue;
        const i64 q = a;
        const wide four_q4=4*power(q,4), q6=power(q,6);
        for (auto it=std::upper_bound(primes.begin(),primes.end(),q); it!=primes.end(); ++it) {
            const i64 p=*it;
            if (3*power(p,3) >= four_q4) break;
            if (3*power(p,5) <= q6) continue;
            const i64 T=p+q-1, pq=p*q;
            i64 first=std::max<i64>(4,pq/(p+2*q-2)+1);
            if (first%2) ++first;
            const i64 last=(pq-1)/T;
            const i64 triples=(last-first)/2+1;
            if (first>last) continue;
            smallest.small_triples+=triples;
            i64 ell=pq-first*T, C=first*(q-1)*(p-1);
            for (i64 N=first; N<=last; N+=2, ell-=2*T, C+=2*(q-1)*(p-1)) {
                const i64 r=C/ell;
                if (r<=p || wide(r)*r>=3*wide(q)*q*p) continue;
                const i64 d=C-r*ell;
                if (d<=0 || d>=q) continue;
                const i64 J=(r+1)*d-ell;
                if (J<=0 || J>=q) continue;
                if (4*wide(d)*J*power(p,3) >= 4*power((N-1)*q,2)+power(p,3)) continue;
                ++smallest.small_coupled;
                exact_test(p,q,N,r,smallest);
            }
        }
    }
    std::cout << "inclusive minimum-prime bound " << limit << '\n'
              << "prime sieve upper bound " << max_b << '\n'
              << "middle-order large-r pair candidates " << middle.large_pairs << '\n'
              << "smallest-order large-r pair candidates " << smallest.large_pairs << '\n'
              << "smallest-order small-r triples before remainder filters " << smallest.small_triples << '\n'
              << "smallest-order small-r coupled survivors " << smallest.small_coupled << '\n'
              << "integer completions in middle / smallest " << middle.roots << " / " << smallest.roots << '\n';
}
