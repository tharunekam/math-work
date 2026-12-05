# Explicit all-modulus location, concentration and full diameter for the original S,T word metric

Write q_n for the first median radius under counting measure on SL₂(Z/n), m_n for any maximizing sphere, and D_n for the true signed diameter. As n tends to infinity over every integer modulus, with natural logarithms,

    max(q_n,m_n) ≤ (22.790091+o(1)) log n,
    D_n ≤ (45.208153+o(1)) log n.

These bounds improve the previous coefficients 24.735 and 49.47 for this same marking. The diameter estimate uses pointwise Fourier inversion rather than doubling the median bound. Moreover all modes are within an absolute bounded distance of the median and, for any fixed ε>0, the fraction beyond (22.790091+ε)log n is O(n^(−δ(ε))) for some δ(ε)>0.

## Exact scalar certificates

Use the Fourier packet inequality from all-modulus-mode-diameter.md at 4cf19e00. Its input is the signed probability on length ≤⌊5.335 log N⌋ supplied by the integral good-word argument. On the exact-conductor d representations, for s=log N/log d its squared operator norm is ≤d^(−f(s)+o(1)), where

    f(s)=max(0,min(2.567s−2,1−.433s)).

For active s the corresponding total squared Hilbert–Schmidt sum with dimension weights is ≤d^(1−f(s)+o(1)); on inactive packets the operator norm is ≤1. These estimates are uniform on the compact active range, with a bounded number of active packets at each conductor.

For top scale X a schedule uses packets at N=X^v for v in a finite header followed by v=aρ^j (j≥0). Omit terms with zero integer radius. Its overall support cost is at most C log X with C=5.335(sum(header)+a/(1−ρ)). The two explicit rational schedules and complete exact breakpoint values are in optimized-schedules.json. They certify the following inequalities for every real z≥1, so in particular for z=log X/log d, 1<d≤X.

| Schedule | Lower bound on Σf(vz) | Support coefficient upper bound |
|---|---:|---:|
| Squared Hilbert–Schmidt sum | 1.0009 | 22.790091 |
| Pointwise inversion | 2.0009 | 45.208153 |

For a finite interval [1,Z], the lower and upper support limits 2/2.567 and 1/.433, and the peak at 1, give all possible breakpoints of the summands. Between consecutive breakpoints the sum is affine, so endpoint values prove the lower bound everywhere. Ignore tail terms aρ^j with aρ^j Z≤2/2.567. At and beyond Z the header vanishes at z and ρz, and f(az)=0, since min(a,header)ρZ≥1/.433. The infinite sum therefore equals its value at ρz. Iteration reduces all z≥Z to the certified interval. The first proof uses 41 breakpoints and the second 57. The floors do not remove active positive-radius packets as d grows. No numerical optimization assumption is used in the verification.

## Two Fourier inequalities

For any convolution of these packet measures, inserting inactive contractions anywhere is harmless. At conductor d, choosing one active packet for its Hilbert–Schmidt norm and all others for their operator norms, Plancherel gives the weighted squared Hilbert–Schmidt sum ≤d^(1−Σ f+o(1)) as proved in the preceding reference.

For pointwise inversion choose any **two** active packets for their Hilbert–Schmidt norms. The product has trace norm bounded by the product of these two Hilbert–Schmidt norms and all remaining operator norms, by the Schatten Hölder inequality. Summing with weights dim(π) and applying ordinary Cauchy–Schwarz to the two selected factors bounds

    Σ_(cond π=d) dim(π) ‖ν̂(π)‖₁ ≤ d^(1−(Σ f)/2+o(1)).

This is an absolute bound for the conductor's contribution to ||G_n|ν(g)−1| at each g, because the Fourier inversion factor π(g) is unitary. The schedule with Σ f>2 has more than two active packets.

Take either schedule at X=n and append four copies at X=Y=exp(log n/√log log n). For d≥Y the first schedule bounds its corresponding Fourier error by d^(−ε₀) for some ε₀>0. Summing over divisors costs n^o(1) more precisely exp(O(log n/log log n)), negligible against Y^(−ε₀). At M≤d<Y the four additional schedules give O(d^(−3)) in either norm for sufficiently large d. Here and above each relevant estimate is used at the actual conductor. Append a section of the uniform measure on level lcm(1,…,⌈M⌉), represented by signed generator words, to kill all nontrivial conductor d<M. Fix M sufficiently large and the summed error is below 1/2 for every sufficiently large n. Its word cost is O_M(1); the four Y-schedules cost o(log n).

In the first case Plancherel bounds the missing mass fraction by the squared error and puts more than half the group inside the specified radius. In the second case the pointwise density differs from one by less than one half at every element. Thus every element has a word in the stated support radius. This proves the two explicit bounds.

## Mode and upper-tail consequences

The fixed principal Cayley graphs form a family of uniform vertex expanders; the finite set of small levels is harmless. One reference is Bourgain and Varjú, “Expansion in SL_d(ℤ/qℤ), q arbitrary,” arXiv:1006.3365, Theorem 1, applied to the full finite symmetric signed generating set of SL₂(ℤ). The expansion implication is also detailed in the fixed-hypercube note. Write λ>1 for a closed-neighborhood expansion factor of sets of mass at most one half. If a=q_n then the mass outside [a−k,a+k] is ≤λ^(−k). Choosing fixed k with this below 1/2 gives a radius in that window with mass ≥1/(4k+2). A larger fixed window makes the total mass outside it smaller than 1/(4k+2), so every mode belongs to it. Thus m_n=q_n+O(1). Iterating upper-tail expansion ε log n further steps past the median gives the stated power saving for the outside fraction (use half the fixed margin to absorb o(log n)). In particular no large remote secondary peak can affect these location bounds. The exact adjacent-rank sign comparisons in the original question remain open.
