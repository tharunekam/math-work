# Middle Euler prime with exponents (4,9,2)

Assume k≥3 is odd, p<q<r are primes, n=p⁴q⁹r², and
kσ(n)=(k+1)n+k−1. This note concerns necessary conditions in that
order. No numerical search over primes or multiplier ranges is used.

Use the established definitions

    N=k+1,   A=N(q−1),   B=kq,   F=1+p+p²+p³+p⁴,
    ℓ=pq−N(p+q−1),   d=A(p−1)−ℓr,
    P=BF,   Q=Ap⁴,   L=Q−P,   G=Q−Lr,
    g=P(r²+r+1)−Qr².

The [published remainder reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/middle-four-two-remainder.md)
gives q≡1 modulo 12, k≤p−2, r>q², 0<ℓ<p−N, r<p²q/ℓ,
and positive integers d,g,G. Its exact equations imply

    g σ(q⁹) = N p⁴r²+(k−1)q,                                    (1)
    G r² = P+g(r−1),       G(r+1)=L+g,
    Q = G(r²+r+1)−gr.                                            (2)

The definitions show that g,G,d are odd: P is odd, Q is even,
L and ℓ are odd, and r is odd. Two useful elimination identities are

    d p⁴ = B r+(p−1)G,             d L=AB+ℓG.                    (3)

Indeed, writing h=q−N gives (p−1)L=ℓp⁴+B by the known formula
L=ℓ(p³+p²+p+1)+h and h(p−1)−ℓ=B. Substitute G=Ap⁴−Lr into
the first identity. To obtain the second, substitute d=A(p−1)−ℓr
and Lr=Ap⁴−G. Further elimination gives

    A[(p−1)dG−ℓB] = G(d²−ℓd+ℓ²)+ℓdg > 0.

This last equality follows by multiplying G(r+1)=L+g by ℓd, then
substituting for ℓr and dL.

## A uniform upper bound on q

**Theorem 1.** Every solution in this order has 27q⁸<p¹⁰. If 3∤k,
then 107q⁸<p¹⁰.

From (1), gq⁹<Np⁴r² because the remaining terms of gσ(q⁹)
already exceed (k−1)q. The published remainder bound gives
G<P/r²+2/q. As G≥1, this implies (1−2/q)G<P/r². Multiplying,

    (1−2/q) gG q⁸ < kN p⁴ F < (1−2/p)p¹⁰.

In the last step use k≤p−2, N≤p−1 and F<p⁵/(p−1). Since p<q,
we obtain gG q⁸<p¹⁰.

Now 8 divides Q since N is even and q≡1 modulo 4. As r is odd,
r²≡1 modulo 8. Multiplying (2) by rG modulo 8 and using G²≡1
gives

    gG ≡ 1+2r (mod 8),       in particular gG≡3 (mod 4).

Modulo 3, since q≡1 and σ(q⁹)≡1, (1) gives g≡2k. If 3|k, then
3|P and (2) gives 3|G because r is a unit. Thus gG≡27 modulo 36,
so gG≥27. If 3∤k, the original equation gives σ(n)≡2 modulo 3.
This requires r≡−1 modulo 3, since otherwise σ(r²)≡0. Hence
r²+r+1≡1, and as 3|Q the last identity of (2) gives G≡−g modulo
3. Both are nonzero, so gG≡11 modulo 12.

For 3∤k it remains to exclude products 11,23,35,47,59,71,83,95.
The [finite residue certificate](verify_middle_residues.py) computes
all possible residue pairs (g,G) independently modulo 9,16,5,11,
by direct evaluation of their defining polynomials and (1).
It uses only necessary residue conditions. In this branch k≥5, so
p,q,r are units modulo 5. Since q≡1 modulo 12, q≥13 and r>q,
both q and r are units modulo 11. The residue p=0 modulo 11 is
retained. All three bases are odd units modulo 3. The certificate
enumerates at most 16⁴ residue quadruples for a single modulus.

For each row below, an entry (g,G;m) means the ordered factors are
impossible modulo m. The list covers all positive factorizations.

| Product | Excluded ordered factor pairs and witnessing moduli |
| ---: | --- |
| 11 | (1,11;9), (11,1;11) |
| 23 | (1,23;9), (23,1;16) |
| 35 | (1,35;16), (5,7;5), (7,5;9), (35,1;16) |
| 47 | (1,47;9), (47,1;5) |
| 59 | (1,59;9), (59,1;5) |
| 71 | (1,71;16), (71,1;16) |
| 83 | (1,83;9), (83,1;16) |
| 95 | (1,95;9), (5,19;16), (19,5;9), (95,1;5) |

This proves gG≥107 for 3∤k. The ordered pair (1,107) passes all
four of these residue tests, which asserts only modular compatibility.

## Separation from rational ratios of the two smaller primes

**Theorem 2.** Let (k,p,q,r) range over any sequence of solutions
in this order with p→∞. For all fixed coprime positive integers a,b
with c=a/b≥1,

    liminf (bq−ap)²/p ≥ 1+c.                                    (4)

In particular, for every ε>0 there are only finitely many solutions
with (q−p)²≤(2−ε)p. Every fixed rational-slope strip
|q−cp|≤C contains only finitely many solutions for each fixed C.

First suppose r≤C₀q² along a subsequence, with C₀ fixed.
The inequality gq⁹<Np⁴r²<p⁵r² gives

    1 ≤ g < C₀²(p/q)⁵.

Thus q/p is bounded above and g is bounded. It follows that r/p²
is bounded above and exceeds 1. The published estimates give
G<(5/4)p²+2/q; alternatively use G<P/r²+2/q with r>q² and
F<(5/4)p⁴. From (3),

    d = (k/p)(q/p)(r/p²) + O(1/p),

so d also is bounded. Pass to a subsequence on which d,g are fixed
positive odd integers, q/p→c₀≥1, and r/p²→v>0. Since
N=(pq−ℓ)/(p+q−1) and 0<ℓ<p, we have k/p→s=c₀/(1+c₀).
Therefore d=s c₀ v. On the other hand, (1) divided by q⁹,
using σ(q⁹)/q⁹→1 and (k−1)q/q⁹→0, gives

    g=s v²/c₀⁹,       g c₀¹²=d²(1+c₀).                         (5)

The number c₀ cannot be rational. If c₀=a₀/b₀ is in lowest terms,
then g a₀¹²=d²(a₀+b₀)b₀¹¹. If either a₀ or b₀ is even, the two
sides have different parity. If both are odd, the left side is odd
and the right side even. This contradiction also covers c₀=1.
Thus any accumulation point of q/p when r=O(q²) satisfies (5)
for bounded positive odd d,g and is irrational.

To drop the extra upper bound on r, set Δ=bq−ap and T=p+q−1.
Exact expansion gives

    (a+b)²ℓ = T J + (a+Δ)(b−Δ),
    J=ab(T+2)+(b−a)Δ−(a+b)²N.

The two factors of the last product sum to a+b, so their product
is at most (a+b)²/4. Since ℓ≥1, T>0 and J is integral, J≥1.
Suppose for a contradiction that Δ²≤(1+c−ε)p along a subsequence
with p→∞, for some ε>0. Then Δ=O(√p), q/p→c, and

    (a+b)²ℓ ≥ T+ab+(b−a)Δ−Δ² ≥ (ε+o(1))p.

Now the bound r<p²q/ℓ implies r=O(p²)=O(q²), contradicting
the rationality of c from the preceding paragraph. This proves (4).
The finite conclusions follow because fixed p admits only finitely
many k<p; the two established quotient formulas then determine q,r.

Theorem 2 does not exclude irrational limiting slopes or sequences
approaching a rational slope with |bq−ap| above this square-root
scale. The original middle-order equality and McCranie's unrestricted
conjecture remain unresolved.
