# Arbitrarily many separated bands in a forced narrow word

This extends [the exact third-word proof](ThirdWordHighBands.md) of e9ada67648f2707a987e3d2664a8b523f30be669. It retains the original registered adjacent-support problem and the predecessor attribution to @kamijyojapan. This is a sufficient obstruction, not a solution of the unrestricted reduction.

In the notation of that proof write z=2^e w with w positive odd, e≥6, 2(e−1)≥R and d=R−e>0. The following first result is entirely deterministic and has no restriction on either cardinality or ordinary height:

Cover the set bits of w by m ordered disjoint integer intervals [j_i,j_i+B_i)⊆[0,d), with j₀=0 and each starting bit present. Inside each interval the choice of marks is arbitrary. Put B=Σ B_i and U=[0,d)∩⋃[j_i,2j_i), counting integer positions. If equality of moments holds then

    ΣS−ΣT ≥ R ( 3d/4 − 17|U|/12 − 18B − 468m ).             (1)

Thus whenever the right side exceeds log₂((d+5)!), equality is impossible. Positions and widths in this test are all read from the second forced ordinary word; no other ordinary bits need to be known.

Two explicit consequences are:

* If w is supported on **at most two arbitrary separated intervals**, each of width at most d/1440, there is no equality for d≥100000. In particular any two isolated high marked bits of z (and no others) are excluded, regardless of their mutual separation, for all sufficiently large d.
* More generally, allow **arbitrarily many** intervals, with each positive start ≥32 times the preceding positive start. The individual intervals may carry arbitrary inner masks and the number of intervals may grow without any fixed bound. If their total width is at most d/2048, there is no equality for d≥2^20.

For the original odd-cardinality case these two conclusions extend to *every* d in their stated width/geometry regimes. Indeed the two-word inverse from ThirdWordHighBands gives x=7+2^(e−1)a, 0<a<2^d, hence |T|≤d+3. All smaller d fall below the previously verified [hundred-million narrow theorem](../leading-term/hundred-million/HundredMillion.md). In particular the original problem has no second-word support of population 1 or 2 above this halfway threshold: for large d singletons have width one within the stated constants, and for all smaller d the old theorem applies.

## Why truncation at a cluster makes the phases usable

Take s=e−1, t=2s−R and ξ=−w/21. The literal third-word calculation already establishes that the d high-variable positions of the input are the low d bits of ξ, the corresponding first ordinary bits are those of 3ξ, and the d third-word positions starting at t are those of F(ξ)+b₀, where 0≤b₀≤96 is the *same fixed integer* throughout this comparison. Their physical weights are R+s+j, R+s+j and 3R+t+j respectively. Extra ordinary bits and the nonnegative fixed 7↦21 area gain may be discarded.

For j_i≤j<j_{i+1} (take j_m=d), let u_i be the prefix of w through position j_i+B_i−1, and ξ_i=−u_i/21. For all three streams the entire segment agrees exactly with that computed from ξ_i, 3ξ_i and F(ξ_i)+b₀. Indeed w≡u_i modulo 2^(j_{i+1}); integer addition, multiplication, division by 21, and binary spreading preserve that congruence. We retain the actual carry b₀; it does not need to be the carry from another full moment equality.

The previous exact table for all positive u_i (147 rational residue classes) gives Δ_i=ρ(3ξ_i)−ρ(ξ_i)≥−1/3 and 2min(Δ_i,0)+3ρ(F(ξ_i))≥3/4. The first two streams settle no later than position j_i+B_i+5 and their periods are at most six. The third settles no later than 2j_i+2(B_i+5)+18 and its period is at most 84. The bounded b₀ is included in this last bound. These are the explicit transient estimates from ThirdWordHighBands applied to u_i<2^(j_i+B_i).

Split our segment into its early part j<2j_i and its late part j≥2j_i. On the early part discard the third-word contribution entirely. On the late part use all three. For the two first-word streams starting anywhere in this segment each population prefix differs from its limiting density times its length by at most B_i+11. Partial summation against the physical weights (<2R, with total variation <R) costs at most 6R(B_i+11) for their difference, separately on either part. On the late part the additional third-word population error is at most 2(B_i+5)+18+84, charged at the minimum weight 3R. The deterministic coefficients of the late and early lengths are therefore at least 3R/4 and −2R/3, respectively. Charging both errors once each costs at most R(18B_i+468) over this entire cluster segment, including when one part is empty.

The early parts are exactly U: at any position in the current cluster segment, the largest previous start is j_i and hence has the largest doubled endpoint. Summing gives (1). The ordinary moment is at least 2^(ΣS); the exceptional moment is below (|T|+2)!2^(ΣT), so a positive margin exceeding the stated factorial rules out collision.

## Explicit constants

For at most two clusters only one start j can be positive and |U|≤min(j,d−j)≤d/2. Thus (1) gives surplus at least R(d/24−18B−936). Widths ≤d/1440 imply B≤d/720, so this is at least R(d/60−936)>Rd/256 for d≥100000. Since R≥2d+2 and log₂(d+5)≤d/256 in this range, Rd/256>(d+5)log₂(d+5).

For positive starts multiplying by at least 32, let j be the last one. The sum of all earlier positive starts is ≤j/31. Therefore |U|≤j/31+min(j,d−j)≤16d/31 (the ratio is largest at d=2j). With no positive starts U is empty. Also m≤2+log₂(d)/5, including zero. The leading term 3d/4−17|U|/12 is at least 7d/372. After paying 18B and 468m, the remaining fraction of d is at least

    7/372 − 18/2048 − 468(2+log₂(d)/5)/d > 1/256

for d≥2^20, since the last quotient is decreasing and the inequality holds at 2^20. The resulting margin again clears the factorial.

The new standalone exact replay compares the separate cluster-prefix rational expressions to the untruncated streams (3,678 congruences), checks the per-segment and total weighted inequalities including actual denominator phases through 3,017 bits, and exercises both short and long gaps. It covers 416 complete fixtures including 208 two-mark examples, plus 140 independent lacunary union checks. These are mathematical/replay results, not a new original kernel or issuer verdict.
