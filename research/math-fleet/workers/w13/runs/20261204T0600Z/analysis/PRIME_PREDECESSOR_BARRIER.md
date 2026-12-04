# Exact prime at shift one still does not complete a fixed-prime sieve

Here τ denotes the positive divisor count. Fix any finite set of primes P. Arbitrarily large multiples n of 360360 simultaneously have the following properties:

1. At every 1 ≤ k < n, twice the number of P-smooth divisors of n−k is at most k+2.
2. n−1 is an actual prime.
3. At shift two, τ(n−2)≥8, strictly exceeding the budget 4.

This strengthens the elementary square examples in [the fixed alphabet note](FIXED_PRIME_ALPHABET_BARRIER.md): a perfect-power obstruction at shift one can be excluded without making the fixed alphabet complete. It is an obstruction to this sieve strategy. These numbers are **not** solutions of the existential problem.

## Infinite family

Enlarge P to include the six prime factors of 360360. Let M be the product of the enlarged P, and choose two distinct odd primes u,v outside P. For each a≥3 the Chinese remainder theorem gives a unit class c modulo Q=M^a uv satisfying

    c ≡ −1 (mod M^a),    c ≡ 1 (mod uv).

Use the established least-prime theorem: for coprime c,Q there is a prime p in this class with p≤C Q^L for absolute constants C,L. See [Linnik, original theorem](https://www.mathnet.ru/eng/sm6196), and [Xylouris, Acta Arithmetica 150 (2011), introductory bound](https://doi.org/10.4064/aa150-1-4). The polynomial size bound matters here; mere infinitude of primes in the progression gives no such bound.

Let n=p+1. Since M^a divides n, n≥M^a. The polynomial bound implies log₂ n=O(a), with constants fixed after choosing P,u,v. For k<2^a, all valuations at primes of P of n−k agree with those of k. For k≥2^a, twice the number of P-smooth divisors of n−k is at most 2(1+log₂ n)^|P|≤2^a for every sufficiently large a. This proves the first property, exactly as in the elementary argument. Because p is odd and equals 1 modulo uv, 2uv divides p−1=n−2. Its eight divisors witness the true failure. Since n≥M^a, these endpoints are unbounded. Linnik's theorem is used only in this ordinary mathematical argument and was not added as a Lean axiom.

## One reproducible full-wheel example

Set P={2,3,5,7,11,13}, M=30030 and **n=50118·30030^64**. This is a 968-bit endpoint. Integer arithmetic gives 2(1+968)^6 ≤ 2^64, so the preceding two-case argument proves **all shifts** satisfy the smooth-part bound. An ordinary division shows 2·17·19 divides n−2. Below is an exact primality certificate for p=n−1; a probable-prime screen was used only to find an example. The much smaller n=32 illustrates the same distinction for the smaller alphabet {2}, independently of the full wheel.

[Certificate data](PRIME_PREDECESSOR_CERTIFICATE.json) · [deterministic verifier](verify_prime_predecessor.py) · [integer replay](PRIME_PREDECESSOR_REPLAY.json).

## Why the integer primality certificate works

The candidate p is odd. Work modulo p with the formal element i satisfying i²=−1. For each q∈P the certificate supplies an integer t with gcd(t²+1,p)=1 and uses

    z=((t²−1)+2ti)/(t²+1).

Its norm is 1. The verifier checks z^(p+1)=1 and gcd(p, Re(z^((p+1)/q))−1, Im(z^((p+1)/q)))=1. All powers are computed by repeated squaring of integer pairs. The gcd condition means the latter power is *not* the identity after reduction modulo **any** prime divisor ℓ of p.

For any such ℓ, the order of z modulo ℓ divides p+1 but not (p+1)/q. Its q-adic valuation therefore equals that of p+1, which is at least 64. In the quadratic algebra over the field of ℓ elements, Frobenius raises i to i if ℓ≡1 mod 4 and to −i if ℓ≡3 mod 4. Hence z^ℓ=z in the first case and z^ℓ=conjugate(z)=z⁻¹ in the second. Its order divides ℓ−1 or ℓ+1, respectively. The choice of sign depends only on ℓ, not on the different parameters t selected for the six q's. Thus F=30030^64 divides that same positive integer ℓ±1. If p were composite, it would have a prime divisor ℓ≤floor(√p); but F>floor(√p)+1. This contradiction proves primality.

The general theorem and example are not formalized in Lean here. Neither the certificate nor the analytic existence proof tests or proves the full exact root. The endpoint's actual shift-two failure is explicitly part of the result.
