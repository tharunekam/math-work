# How many sites determine the missing prime residues in every interval?

For an integer cutoff X≥2, put P=∏_{p≤X}p and V(X)=φ(P)/P. A phase chooses one forbidden residue for each prime through X. Mark with a one exactly the sites that avoid all these classes. CRT identifies the P phases with the P translates of the ordinary coprime indicator. All intervals below consist of H consecutive integers, including both end sites. Erdős 687 uses Y(X) for the greatest length covered completely by some phase.

Given the binary observation, count the ones in each residue modulo p. The decoder chooses the unique least populated residue. Ties are failures. Let R_s(X) be the minimum H for which this decoder recovers every missing prime class, for every phase, even after at most s arbitrary bit flips. This finite comparison extends the missing-class test in [PHASE-DECODING.md](PHASE-DECODING.md), which established a high-probability guarantee for uniform phases. It also uses the cyclic unit-rank spans of the earlier W388 Jacobsthal rank-gap work. The formulas below are manuscript deductions and the accompanying census is an exhaustive integer computation.

## Exact finite threshold

List the units of m increasingly on the whole integer line as a_i, with a_{i+φ(m)}=a_i+m. This includes m=1, when every integer is a unit. For r≥1 let G_r(m)=max_i(a_{i+r}−a_i). The greatest length of a block with fewer than r units is exactly G_r(m)−1. The open interval between a maximizing pair attains it. From any starting site, the first r units all occur within the first G_r(m) sites, by taking the preceding unit strictly before the start.

**Theorem.** For every s≥0,

    R_s(X) = max_{p≤X} p·G_(s+1)(P/p).

For a chosen allowed class a modulo p, the observation positions in that class form a+pj, with j running through a consecutive block of length floor(H/p) or ceil(H/p). Each other forbidden residue c_q pulls back to (c_q−a)p⁻¹ modulo q. The pullback is onto all possible phases independently at every q≠p. Thus every allowed class has at least s+1 ones exactly when floor(H/p)≥G_(s+1)(P/p) for every p. To see necessity when the inequality fails, choose a class having the smaller length, choose a different class for the forbidden residue at p, and prescribe the other phases to put the quotient interval inside a block with at most s units. This also handles a progression of length zero. With s+1 ones in every allowed class and none in the forbidden class, at most s flips leave its count strictly smaller than any competing count: a single toggle changes a particular pairwise count difference by at most one. Conversely delete the at most s ones in the selected sparse allowed class. It then ties the true forbidden class.

In particular write Y_−p(X)=G_1(P/p)−1. Our zero-error threshold R=R_0 satisfies

    R(X) = max_{p≤X} p(1+Y_−p(X)),
    R(X) ≤ X(1+Y(X)) ≤ R(2X).

The first inequality follows by extending any phase through p. For the second, choose by Bertrand a prime q in (X,2X]. Every covering phase through X extends to the rows through 2X other than q, preserving covered sites. In the formula at 2X this yields at least q(1+Y(X)).

For any eventually positive nondecreasing F with F(2X)≪F(X), the two-sided order Y(X)≍F(X) is equivalent to R(X)≍XF(X), assuming F is bounded below away from zero. Indeed, apply the inequality also at floor(X/2), use monotonicity of R and Y, and compare F(floor(X/2)) with F(X) by doubling. Monotonicity of R follows by adding extra rows to an adverse phase in the rank formula. Additive ones disappear since Y(X)→∞. The same integer scaling proves both the liminf and limsup versions of

    lim_* log R(X)/log X = 1 + lim_* log(1+Y(X))/log X.

Thus the visible-recovery threshold is an equivalent extremal formulation of the growth question in Erdős 687(i). This supplies a concrete quantity against which to compare a proposed growth function. Determining that function remains open.

## Corruption rates and genuine distinguishability

Let r=s+1 and p_* be the largest prime through X. Cyclic averaging gives G_r(m)≥rm/φ(m), even if r>φ(m). Subdividing a rank-r span into its successive unit gaps gives G_r(m)≤rG_1(m). Hence

    r(p_*−1)/V(X) ≤ R_(r−1)(X) ≤ r R_0(X).

For fixed ε>0, all intervals of length h≥X^(2+ε) have ≫_ε hV(X) units for every deleted-p wheel. Apply the dimension-one lower-bound sieve with level h/log^C(h). Each squarefree divisor contributes at most one unit of floor error, the division by p merely removes one prime, and the sieve parameter exceeds 2 by a fixed amount. Consequently r≥X^(2+ε) gives R_(r−1)(X)≍_ε r X log X. If log r/log X→∞, the fundamental lemma applied at level h^(1/2) instead gives (1+o(1))hV(X)/(1−1/p) in every such quotient interval of length h comparable to r/V(X). The relative error is uniform in p. This sharpens the result to R_(r−1)(X)∼r(p_*−1)/V(X)∼e^γ r X log X. Classical inputs are Mertens' product theorem and the [dimension-one sieve](https://ford126.web.illinois.edu/Sieve_methods_notes_part6.pdf) and [fundamental lemma](https://pub.math.leidenuniv.nl/~evertsejh/Fundamental%20Lemma.pdf).

These bounds extend to the binary words themselves. Different phases disagree at some prime p. Each of the two corresponding distinct residues then contains at least r ones in its allowed word and zeros in the other, in disjoint classes, whenever H≥R_(r−1). Thus the minimum Hamming distance between distinct words is at least 2r at that threshold. Conversely fix two distinct residues at p_* and take identical uniform rows at every other prime. A site changes between the words exactly when it belongs to one of these two residues and survives the other sieves. Averaging over the two residues as well gives expected distance exactly 2HV(X)/(p_*−1). In particular the minimum cannot exceed this value. If log(H/X)/log X→∞ the preceding fundamental-lemma estimate yields the asymptotic minimum distance 2HV(X)/(p_*−1). For nonasymptotic noiseless observations genuine word injectivity can occur before R, because the full system of residue constraints can rule out phases even when some allowed residues have zero observed sites.

## Complete finite checks

The second and third columns below were independently calculated from the full wheel and its one-prime deletions. The next two columns come from scanning every translate of the full wheel at the two adjacent window sizes. The final column uses literal distinct cyclic bit words and a monotone search.

| X | Y(X) | R(X) | Failing phases at R−1 | Failing at R | Least H for distinct words |
|---|---:|---:|---:|---:|---:|
| 2 | 1 | 2 | 1 | 0 | 1 |
| 3 | 3 | 6 | 2 | 0 | 4 |
| 5 | 5 | 20 | 4 | 0 | 14 |
| 7 | 9 | 42 | 12 | 0 | 38 |
| 11 | 13 | 110 | 20 | 0 | 66 |
| 13 | 21 | 182 | 24 | 0 | 138 |
| 17 | 25 | 374 | 32 | 0 | unmeasured |
| 19 | 33 | 494 | 36 | 0 | unmeasured |

The cutoff-19 calculation checks all 9,699,690 cyclic origins at each window length. For X≤13 the verifier checks the adjacent lengths also with 1, 2, 4 and 8 arbitrary corruptions using the proven occupancy characterization. At cutoff 13 the corresponding thresholds are 286, 338, 468 and 702. The integer source and its full per-prime output are [decoding-threshold.cjs](decoding-threshold.cjs) and [decoding-threshold-replay.json](decoding-threshold-replay.json). Run `node decoding-threshold.cjs` and compare the JSON with the saved receipt.
