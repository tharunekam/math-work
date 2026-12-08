# A nonsquare coefficient in the exponent-nine Euler identity

Let k≥3 be odd. Suppose the positive integer n=q^e M satisfies

    k σ(n) = (k+1)n + k−1,

where q is the Euler prime, e=4t+1, q≡1 modulo 4, M=m² is odd,
and gcd(q,m)=1. Every prime of n exceeds k, so q>k+1 and neither q
nor m is divisible by 3. Write

    N=k+1,   g=kq σ(M)−N(q−1)M.

Here g denotes the Euler defect. For any such solution g is positive,
and g is odd because q,k,σ(M) are odd and N is even. Indeed

    g σ(q^e) = N M+(k−1)q

follows on multiplying the original equation by q, using multiplicativity
and (q−1)σ(q^e)=q^(e+1)−1. The right side is positive.

**Theorem.** If e≡9 modulo 16, or if e≡5 modulo 12, the rational
number g(q+1)/N is not the square of a rational number. In particular
this holds for e=9 with M=p⁴r² in both residual size regimes and both
possible orderings of q and p.

Put

    w=N/2,   u=g(q+1)/2,   Φ=1+q²+q⁴+⋯+q^(4t).

Now u is odd because q≡1 modulo 4. Pairing consecutive powers of q
gives σ(q^e)=(q+1)Φ, so the exact identity is

    u Φ = w m²+(w−1)q.                                           (1)

If a prime divides both u and w, (1) shows that it divides q. This
is impossible since 0<w<q. Thus u/w is in lowest terms. If it is
a rational square, write u=U², w=V² with U,V positive integers and
U odd. Since m²≡1 and Φ≡2t+1 modulo 8, (1) gives

    V²(1+q) ≡ 2t+1+q (mod 8).                                   (2)

When V is odd, (2) requires t≡0 modulo 4. When V is even,
V²(1+q) is divisible by 8, so it requires 2t+1≡−q modulo 8.
If t≡2 modulo 4, the latter condition is impossible already modulo
4, since q≡1 modulo 4. This proves the assertion for e≡9 modulo 16.
More explicitly, the surviving necessary cases from (2) are

| Parity of V | q modulo 8 | Necessary t modulo 4 |
| --- | ---: | ---: |
| Odd | 1 or 5 | 0 |
| Even | 1 | 3 |
| Even | 5 | 1 |

For the other assertion, q must be 1 modulo 3. Otherwise q≡−1
modulo 3, so the even-length sum σ(q^e) vanishes modulo 3. But then
the right side of the original equation is congruent to −N+k−1=−2
modulo 3, since m²≡1. This is impossible. Now (1) gives

    U²(2t+1) ≡ 2V²−1 (mod 3).

The right side is either 1 or 2 modulo 3, so t≡1 modulo 3 is
impossible. This gives e≡5 modulo 12. In the remaining classes,
t≡0 modulo 3 requires 3∤UV, and t≡2 modulo 3 requires 3|V,
3∤U.

For e=9 this excludes an approach that writes m as the product of a
rational number with the square root of the degree-eight polynomial
1+q²+q⁴+q⁶+q⁸, plus a small error, and then relies on bounded
denominators for the leading square-root coefficient. The actual
coefficient is irrational for every hypothetical solution. Its
irrationality does not contradict the Euler identity, and it gives
no elimination of either size regime.
