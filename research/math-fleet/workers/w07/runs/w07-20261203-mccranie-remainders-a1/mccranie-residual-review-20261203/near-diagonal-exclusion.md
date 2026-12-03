# The two smaller primes cannot lie within √p

Assume a solution n=p⁴q⁹r² with odd k≥3 and primes p<q<r.
Use N=k+1, ℓ=pq−N(p+q−1), d,g,G as in the
[middle-order delta](middle-order-delta.md). In particular q≡1
modulo 12, the gaps d,g are odd and positive, 0<ℓ<p−N,
k<q/2, and r>q².

**Theorem.** Every such solution satisfies (q−p)²>p. If
q−p is divisible by 4, the stronger inequality
(q−p−2)²>4p holds. Both conclusions hold without a finite
enumeration or an asymptotic exception.

Write s=q−p, T=2p+s−1 and J=2p+s+1−4N. Direct expansion gives

    4ℓ=TJ−s²+1,              4(p−N)=2p−s−1+J.

The integer J is positive since ℓ>0 and s≥2. Substituting these
identities into ℓ<p−N gives

    0<J<1+s(s−2)/(2p+s−2).                                      (1)

In particular s=2 is impossible. If s is divisible by 4, then
J≡3 modulo 4, since p is odd. Substituting J≥3 in (1) gives
(s−2)²>4p, proving the second assertion.

For the first assertion suppose s²≤p. The right side of (1)
is less than two, so J=1 and

    N=(2p+s)/4,              ℓ=(2p+s−s²)/4 ≥ p/4.

Since N is even and q=p+s≡1 modulo 4, we get s≡2 modulo 8.
The value s=2 is already excluded. If s=10 then p=q−10≡0 modulo
3, contradicting p>k≥3. Consequently s≥18 and p≥324. In particular
q/p≤1+1/√p≤19/18. From ℓr=N(p−1)(q−1)−d and N<q/2 we obtain
r<2q².

By the established remainder bound, G<(5/4)p²+2/q<(3/2)p².
Thus E=(p−1)G/p⁴ satisfies 0<E<3/(2p)≤1/216.
The exact identity d p⁴=kqr+(p−1)G now gives

    0<d=kqr/p⁴+E < (19/18)⁴+1/216 <3.

As d is odd, d=1 and r=p⁴(1−E)/(kq).

Write F=1+p+p²+p³+p⁴. The Euler identity gives the two strict bounds

    k p⁴r² < g q⁹ < N p⁴r² .

For the lower bound use
g q⁹=kF(r²+r+1)+(k−1)(q−1). For the upper bound use
gσ(q⁹)=Np⁴r²+(k−1)q and g(σ(q⁹)−q⁹)>(k−1)q.
Substituting the expression for r and k<q/2 now gives

    g > 2(p/q)¹²(1−E)²
      > 2(18/19)¹²(215/216)² > 1.

The numerical comparison is equivalently
2·18¹²·215²>19¹²·216² and uses only positive integers.
Conversely p<q and 0<E<1 give

    g < (p/k)(1+1/k).

Since k=N−1≥p/2−1, p≥324 implies k≥3p/8 and k≥16. The last
upper bound is at most (8/3)(17/16)<3. No positive odd integer
g satisfies 1<g<3. This proves the theorem.

The argument leaves the range (q−p)²>p and other orderings or
exponent patterns open. It does not resolve McCranie's conjecture.
