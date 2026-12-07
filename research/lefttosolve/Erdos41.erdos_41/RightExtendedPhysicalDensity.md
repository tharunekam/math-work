# Extending the low physical-count interval past its endpoint

Let C(T) count A∩[1,T] for an infinite integer B₃ set. Define p=1544247915653983, q=10^15, and a=(q/p)^(1/3). For each s>a let E(s) consist of the positive integers T with C(T)<s T^(1/3). Its upper natural density is at least

    1 − (a/s)^3 / (1 + (s−a)^3/6).

In particular the upper natural density of the times satisfying C(T)^3<T is **strictly greater than 3527/10000**. The final interval reaches past a cofinal low endpoint. The proof uses the local B₃ packing bound as well as the low endpoint itself.

## How far the low interval extends

The actual upstream-predicate result `OriginalCubicCounting.elliptic_cofinal` supplies arbitrarily large N with C(N)<a N^(1/3). Up to N, monotonicity gives every integer T between ceil((a/s)^3 N) and N in E(s). [OriginalCubicCounting.lean](OriginalCubicCounting.lean) · [Kernel receipt](receipts/original-positive-counting-kernel.json)

Let m=C(N+h)−C(N) for an integer h≥1. The m sites belong to [N+1,N+h]. For m≥1, signed interval packing gives

    m + m choose(m,2) ≤ 3(h−1)+1.
    (m−1)^3 ≤ m³−m²+2m = 2(m+m choose(m,2)) ≤ 6h−4.

The first inequality counts m old sites and the signed sums consisting of an unordered pair plus a negative site distinct from them. Equality of signed sums reduces to the original triple condition. These labels lie in an integer interval of width 3(h−1). Thus m≤1+(6h)^(1/3), also valid at m=0. [IntervalPacking.signed_interval_packing](IntervalPacking.lean)

Fix δ strictly between 0 and (s−a)^3/6. Uniformly for 0≤h≤floor(δN),

    C(N+h) < (a+(6δ)^(1/3)) N^(1/3)+1 < s N^(1/3)

once N is sufficiently large. The strict slack in the choice of δ absorbs the additive one. Consequently every integer from ceil((a/s)^3 N) to N+floor(δN) lies in E(s). Dividing its cardinality by N+floor(δN) gives the lower bound 1−(a/s)^3/(1+δ) for the upper density. Let δ increase to the stated limit.

For the unit test one may take the single rational δ=1/2448. All required scalar signs have short integer certificates:

    p·865156³ − q·10¹⁸ = 681376758688412734428884928 > 0,
    2448·134844³ − 6·10¹⁸ = 2142391990213632 > 0,
    6473·2449·p − 10000·2448·q = 140411140067591 > 0.

The first two give a+(6/2448)^(1/3)<1. The third gives 1−2448q/(2449p)>3527/10000. In comparison, the exact endpoint alone gave 1−q/p≈0.35243558. The full continuous expression from the first display is approximately 0.352700099 at s=1.

There is a concrete unit-threshold cutoff. Take N≥62500³=244140625000000. If the unit test first failed at T in [N,N+floor(N/2448)], write x=C(N), y=C(T), so y³≥T≥N and y≥62500. The old endpoint bound gives 1000000x<865156y. The local growth bound gives 2448(y−x−1)³≤6y³ with natural subtraction. Since 2448·134828³−6·10¹⁸=6081504439296>0, this forces 1000000(y−x−1)<134828y. Adding both inequalities and using y≤x+(y−x−1)+1 gives 16y<1000000, a contradiction. The elementary integer argument is stated in [RightTerminalWindow.lean](finite-packing/RightTerminalWindow.lean).

The same right-hand extension applies to the bounded physical endpoints H of the second elliptic grid in [EllipticPhysicalTerminalDensity.md](EllipticPhysicalTerminalDensity.md). To keep H+floor(δH)≤X, choose the grid dilation using X/(1+δ). Its ratio ρ=(L/U)^3 is unchanged in the limit. The lower natural density at s is therefore at least ρ times the first displayed bound. This last assertion uses the explicit shell input as detailed in that note.
