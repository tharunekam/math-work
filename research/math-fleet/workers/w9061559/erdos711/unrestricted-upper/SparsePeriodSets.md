# The sparse-period estimate with a divisor bound

For a dyadic scale X let D be a set of m≥1 distinct periods in (X/2,X], and choose one translated progression of even length L per period. Suppose their union is contained in a block of XL integer slots and has at most m points. Put W=max(exp(exp(1)),X/m). Then there is an absolute constant c such that

    L³ ≤ c m exp(c log W / log log W).                           (1)

In particular the loss depends on the inverse density X/m, even when the selected periods are extremely sparse. All translates can be chosen independently. The reduction below uses the actual-fibre and complementary-divisor estimates from UniformFourThirds.md.

Write S(e)=Σ_{b|e}1/b, T(e)=Σ_{b|e}1, and A=m⁻¹Σ_{e∈D}S(e). Counting multiples of b in D gives

    A ≤ Σ_{b≤X} (1/b) min(1, X/(mb)) ≪ 1+log W.

The midpoint and endpoint estimates in the main proof give

    m L³ ≪ A [m² + Σ_{e,f∈D} S(e) T(gcd(e,f))].

In the last sum split at gcd(e,f)=W⁴. For gcd≤W⁴ we have T(gcd)≤exp(O(log W/log log W)), so this part is at most m² A exp(O(log W/log log W)). For clarity, the divisor bound T(h)≤exp(O(log h/log log h)) follows by splitting the prime factors at √(log h). Primes below this cutoff contribute at most √(log h) log(1+log₂ h) to log T(h). Above it the total multiplicity is ≤2 log h/log log h and each exponent a contributes log(a+1)≤a log 2. Bounded h can be absorbed in the absolute constant.

For an actual gcd h>W⁴ write e=hi and f=hj and enlarge the sum by discarding coprimality and D-membership. The elementary inequality S(hi)≤S(h)S(i) follows prime by prime. Also Σ_{i≤Y}S(i)≤ζ(2)Y by reversing the divisor sum. Therefore the large-gcd part is at most

    ζ(2) X² Σ_{h>W⁴} T(h) S(h) / h² ≪ X² W^(−3) ≪ m².

Here S(h)≤T(h) and T(h)²≪h^(1/4) follow from the divisor bound just proved. The tail of Σ h^(−7/4) above W⁴ is O(W^(−3)). Both factors 1+log W from A are absorbed into the exponential in (1). This proves (1) without a distributional assumption on D.

## A common interval for a thin prescribed set

Let m of the periods in {1,...,n} be prescribed, with an arbitrary residue class for each. For W=max(exp(exp(1)),n/m), every interval of

    O(n m^(1/3) exp(O(log W/log log W)))

consecutive integers contains distinct representatives of all the prescribed residue classes. The estimate also holds when every class is zero. The factors hidden in both O symbols are absolute.

Here is the uniformity detail when allocating the dyadic blocks and checking Hall subfamilies of different sizes. Define Φ(w)=log w/log log w for w≥exp(exp(1)), extending constantly for smaller positive w. As a function of log w this is nondecreasing and satisfies Φ(uv)≤2[Φ(u)+Φ(v)] for u,v≥1, by bounding uv≤max(u,v)². For any fixed c, exp(cΦ(t))≪_c t as t≥1 varies, since Φ(t)=o(log t). In a given band X≤2n, let r≤m be the size of any nonempty Hall subfamily. Then X/r≤(2n/m)(m/r), hence

    r exp(c Φ(X/r)) ≪ m exp(O(Φ(n/m))).

Thus a single even L=O(m^(1/3) exp(O(Φ(n/m)))) suffices for every subfamily of every band, with L³ strictly exceeding its bound in (1). Each dyadic block of XL slots has L candidate sites for each row. Hall's theorem in disjoint blocks now finishes the argument, since Σ X≤4n. This is a written corollary. The asserted order is an upper estimate, with no optimality or Lean-verification claim.


## Arbitrarily separated sparse progressions

Let a finite set A of s integers contain one k-term AP for each of m distinct steps in {1,...,n}, where k≥4. The sparse estimate extends to the quantitative inequality

    m ≪ s exp(O(Φ(n/m))) [ √m/k^(3/2) + m^(1/3)/k ].            (2)

In particular, any m such independently placed progressions admit a system of distinct representatives if each has length at least C m^(1/3) exp(C Φ(n/m)). There is no common-span assumption here. For n bounded by a fixed power of m this threshold is m^(1/3+o(1)) as m→∞.

To prove (2), let L be the greatest even integer ≤k. In each dyadic band X use the two-layer folding construction of UnboundedProgressionExpansion.md, obtaining a union of s'≤2s sites across r rows in an interval of 2XL slots. Empty bands are omitted. For the bands X≤m, the absolute estimate (proved there) gives

    Σ_{X≤m} r ≪ s [ √m/L^(3/2) + m^(1/3)/L ]

by two geometric sums. For X>m there are O(1+log(n/m)) bands. Write α=r/s'. If αL<2K then α≤2K/L. If αL≥2K, the variable-degree midpoint estimate from the same note gives

    (r²/s') L³ ≪ A₀ [ r s' + α^(−2) Σ_{e,f in band} B(e,f) ],

where A₀=r⁻¹Σ_e S(e). The factor 2 in the folding span changes only absolute constants. The divisor estimate above applied to these r rows bounds both A₀ and A₀ r⁻² Σ B by exp(O(Φ(X/r))). Put Q=r exp(C Φ(X/r)), with a sufficiently large absolute C. Substitution yields

    L³ ≪ Q (α^(−2)+α^(−3)),
    r/s' ≪ 1/L + (Q/L³)^(1/2) + (Q/L³)^(1/3).

The absorption argument for subfamily size shows Q≪m exp(O(Φ(n/m))). Summing over the high bands and absorbing the factor 1+log(n/m) into exp(O(Φ(n/m))) establishes (2). Apply (2) to each Hall subfamily of r≤m rows; the same absorption inequality with r in place of m bounds uniformly the threshold r exp(O(Φ(n/r))) for the cube of its row length. A sufficiently large leading constant therefore forces its union to contain ≥r sites. This proves the selection statement for arbitrary placements.

The quantitative assertion (2) also covers k=2,3 after enlarging its absolute constant. Every positive step occurs as the difference of two distinct sites, so m≤s(s−1)/2. This gives the required term s√m/k^(3/2) in those two cases. A single-site progression can realize every step, so k=1 has a different behavior.
