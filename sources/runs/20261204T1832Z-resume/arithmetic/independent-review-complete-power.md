# Independent review of the complete-power sector at defect one

Reviewed e183585c4184fba577dce0a18902d4804c7c7895 in tharunekam/math-work, 2,845 UTF-8 bytes, SHA-256 85290bc9ab282309b3a11f36159f52a7ea4678b8d4ff676dde74e5e6c88dac31. Verdict: PASS. The stated weight sum is finite for each fixed 0<ε<2, including all actual defect-one roots that have some representation 3m+1=V^d with d≥2, V≥2, V≤d^(2−ε).

## The cyclotomic witness

Write V^d=4φ(m)=3m+1. Then V is even, 3∤V, and φ(m) divides V^d exactly as an integer. In particular the factor 2 in rad(d), if present, already divides V.

For an odd prime q|d, S=∑_{j=0}^{q−1}V^j divides V^q−1, hence V^d−1=3m. Since V≥2 and q≥3, S>q. If V is not congruent to 1 modulo q, then (V−1)S=V^q−1≡V−1 modulo q, so S≡1 modulo q. This covers q|V as well. If V=1+qb, expansion gives S≡q+qb·q(q−1)/2≡q modulo q², using odd q. Thus v_q(S) is either zero or one. The inequality S>q now supplies a prime p|S different from q.

One has p∤V from S≡1 modulo every prime dividing V, and p∤V−1 since otherwise S≡q modulo p and p would equal q. As V^q≡1 modulo p and q is prime, the multiplicative order is exactly q. Hence q divides p−1. This rules out p=2 and p=3 without any assumption on whether 3 divides m. In particular p|3m implies p|m. For every prime dividing m, p−1 divides φ(m) by the Euler product, even in the presence of prime powers. It follows that q|(p−1)|φ(m)|V^d, so q|V. If q=3 this contradicts 3∤V, thereby excluding 3|d; it creates no omitted witness case. All prime factors of d therefore divide V.

## Counting representations

For N=3m+1, the maximal exponent e in a perfect-power representation is the gcd of its positive prime valuations. Every representation N=V^d has d|e and V=U^(e/d), where U is the primitive base. Thus e≥d and U≤V. Because 2−ε>0 in the stated range, V≤d^(2−ε) implies U≤e^(2−ε). The converse follows by choosing the maximal representation itself. The class can equivalently be described by either quantifier.

For fixed d there are at most floor(d^(2−ε)/rad(d)) admissible bases by divisibility. A pair (V,d) determines m=(V^d−1)/3 uniquely if m is an integer, and every actual m being summed is represented at least once. Duplicate or spurious pairs may be included in an upper bound. Since 8φ(m)=2V^d, the weight is at most 1/(d log 2)². Multiplication by the base count gives precisely the claimed majorant, up to the universal constant (log 2)^(−2).

For each fixed ε>0, the local excess for p in ∑_d 1/(d^ε rad(d)) is p^(−1−ε)/(1−p^(−ε)). The denominator is at least 1−2^(−ε)>0, so the excesses sum absolutely by comparison with ∑_{n≥2}n^(−1−ε). The products over finite sets of primes are bounded, since log(1+t)≤t; monotone convergence exhausts all integers. The convergence is pointwise in ε, as asserted. If ε≥2 the proposed base-sector inequality itself has no admissible V≥2. There is no claim of membership of arbitrary defect-one solutions in this sector. This review certifies the elementary paper argument only.
