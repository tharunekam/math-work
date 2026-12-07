# Five arbitrary second-word bands; all separations allowed

For a narrow W403 equality, let z be the second forced ordinary word, at physical exponents [2R,3R). Write z=2^e w with w positive odd, e≥6, e<R, and 2(e−1)≥R. Put d=R−e. Then **z cannot have between one and five marked positions**, regardless of their separations, in the original odd-cardinality problem. A stronger result allows arbitrarily many choices within each of up to five intervals: w may have any contents in these intervals, whose starts and gaps are arbitrary, provided each width is at most d/200000.

For arbitrary parities these conclusions hold at d≥2^24; smaller d in the original problem is handled by the earlier [hundred-million theorem](../leading-term/hundred-million/HundredMillion.md), since the exact inverse gives |T|≤d+3. This removes the separation condition of [SeparatedThirdWordBands.md](SeparatedThirdWordBands.md) for these shapes. The earlier theorem still allows an unbounded number of bands in its lacunary regime. All are new obstructions in the reduction initiated by @kamijyojapan; no complete unrestricted registered proof or filing is asserted.

Here is also the general effective criterion. If m intervals of maximum width B cover w and their distinct starting bits are present, set

    N_m = 1 + 2m + m(m+1)/2,   E = 20B + 20 ceil(log₂(m+1)) +1000.
    ΣS−ΣT ≥ 3Rd/(4·2^(m−1)) − d(d−1)/12 − R(N_m E+112).       (1)

Any lower bound greater than log₂((d+5)!) excludes equality. Thus for any fixed m with B=o(d), all sufficiently large d with limsup d/R<9·2^(1−m) are impossible. This is an explicitly conditional bound for the remaining shapes, not an assumption that the displayed numerical cutoffs are sharp.

## Slice the square as well as the binary streams

Write w=Σ 2^{j_i}w_i on the disjoint intervals of widths ≤B, with j₀=0. Use s=e−1, t=2s−R, ξ=−w/21 and the fixed integer carry c in [0,96] from [ThirdWordHighBands.md](ThirdWordHighBands.md). For positions 0≤i<d, the three relevant bit streams are ξ, 3ξ and F(ξ)+c. Their physical weights are R+s+i, R+s+i and 3R+t+i=2(R+s)+i. The first is subtracted, the other two added. All other contributions arising from the original ordinary words, after accounting for the fixed 7↦21 blocks, are nonnegative.

Cut [0,d) at the individual starts j_i, their doubles, and every pair sum j_i+j_k. For one resulting integer cell [l,u) let V be the sum of the clusters with j_i≤l, let P sum those with 2j_i≤l, and let A sum all **ordered** products of cluster terms with j_i+j_k≤l. Then the three literal streams agree through position u−1 with

    −V/21,     −V/7,     F(−P/21)+(P²−A)/147+c.               (2)

Indeed the ordinary square term in F(ξ) is −w²/147, and w²≡A modulo 2^u. The two spread terms depend only on the clusters starting at j for which 2j<u, because binary spreading doubles the valuation of a difference. All such starts are in P. This proves (2) directly, including at coincident event positions.

The previous 147-class exact rational computation gives Δ=ρ(−V/7)−ρ(−V/21)≥−1/3. Here ρ is the mean bit population in the eventual 2-adic period. For a cell with P=V, also A=V²: the third stream and both first streams are in the joint case with 2min(Δ,0)+3ρ(F)≥3/4. Call these cells good.

## The incomplete third-word phase, including the integer exception

For every other cell, the third stream in (2) has the form F(−P/21)+r/147 plus an integer; P is positive. There are 147 choices for P modulo 147 and 147 for r modulo 147. The replay computes all **21,609** exact rationals by periodic binary division and geometric summation in base four. The 21,602 nonintegral cases have denominator dividing 28,665, period ≤84, and density at least **1/6**. This calculation allows every shift, not just those seen in sampled inputs. Reduction of P by multiples of 147 changes F only by an integer, as proved in ThirdWordHighBands. Noninteger phases are unaffected by any integer translation.

The remaining seven cases have 21|P and r≡49 mod147 and require separate treatment: a negative integer has tail density one, while a nonnegative integer has tail density zero. Write P=21q. For positive q, F(−q)<0. In fact σ(−q)=−1/3−σ(q−1), giving F(−q)=−3q²+5/3+6σ(q−1)−σ(3q−1). For q≥2 write q−1=Q+v with Q a power of two and 0≤v<Q. Then σ(q−1)≤Q²+v² and σ(3q−1)≥4Q², so the last expression is negative; for q=1 it equals −16/3.

An integer phase can occur only in a bad cell. At least one cluster there has l/2<j≤l. Its product with the constant low bit occurs twice in A−P²; hence A−P²≥2^{j+1}. If l≥28, (A−P²)/147>96 and the *actual* integer in (2) is strictly negative even after adding c. If instead l<28, the next boundary is no later than 2j≤54, so all possible incorrectly-signed integer cells lie among the first 56 positions. They cost a total of at most 112R if the third stream is discarded and the first loss charged at 2R per position. The replay explicitly exercises both a negative integer cell and an early nonnegative integer cell. Treating all seven as nonintegers would be incorrect.

## Area, uniform transients and the five-band constant

In a good cell the density contribution at each position is ≥3R/4, using the first weight ≤2R, the third ≥3R and the joint table. In every other cell except the checked early-integer exception, its contribution is at least

    −(R+s+i)/3 + (2(R+s)+i)/6 = −i/6.

The second-word bits and all unused ordinary bits can be ignored here. We now bound the cost of replacing actual bits by densities. Put λ=ceil(log₂(m+1)). The integers V and P have magnitudes <2^(l+B) and <2^(floor(l/2)+B) respectively, and 0≤A≤m²·2^(l+2B). By the earlier rational spread bound, the absolute size of (2)'s third term is ≤2^(l+2B+2λ+13). Since its reduced denominator divides 28665, its binary long-division state has reached the periodic range by position l+2B+2λ+30. This includes negative integer states, which settle at −1. The first two states settle by l+B+5 and have periods ≤6. Thus each partial population in the cell differs from the predicted density by at most B+11 for each first stream, and 2B+2λ+114 for the third. Partial summation, including the variation in physical weights along the cell, costs <3R times each first discrepancy and <5R times the third. The total is ≤RE per cell. Empty or truncated cells need no separate assumption.

There are at most N_m cells. The bad cells lie in the union of [j_i,2j_i) for the m−1 positive starts, and the remaining good length is at least d·2^(1−m). Indeed a union of r such intervals inside [0,d) covers at most (1−2^(−r))d. With largest start j, use the induction hypothesis up to j, then add at most min(j,d−j); the maximum covered fraction is at j=d/2. Finally Σ_(0≤i<d) i/6=d(d−1)/12. Adding the good-cell gain, bad-cell lower bound, all transient charges and the exceptional prefix cost proves (1).

For m≤5, R≥2d+2 implies that the first two terms of (1) leave at least Rd/192. At d≥2^24, m≤5 and B≤d/200000, N_m≤26 and

    1/192 − 26·(20/200000+1060/d) −112/d > 1/2048.

It follows that ΣS−ΣT>Rd/2048>(d+5)log₂(d+5) in this range. For instance log₂(d+5)≤d/2048 there and R>d+5. This contradicts the moment comparison. Width-one bands automatically qualify in this range.

The accompanying independent arithmetic replay covers all 21,609 shifted phases, both signs of the integer exception and 8,718 exact rational event-cell congruences across 296 input fixtures extending to 1,391 bits. Its finite computations supplement the all-height proof above. The earlier packet separately checked the literal third-word extraction directly from both integer moments.
