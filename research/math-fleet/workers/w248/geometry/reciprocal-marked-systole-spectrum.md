# The exponent of reciprocal first-collision witnesses at every fixed marked cutoff

Fix c>2/log α and a fixed local matrix C∈SL₂(ℤ/q). Count the n in [N,2N] for which there is X∈SL₂(ℤ) with X≡C modulo q, ||X||_F²=n and 4|X|≤c log n in the integral signed word metric. This count is N^(F(c)+o(1)), where the exponent is independent of q,C. Each witness gives an actual signed and projective principal relator of length ≤c log n+O(1) by taking P=XXᵀ, P²≡−I. This theorem counts levels with this particular reciprocal witness. Its lower bounds apply also to the full first-collision population; other mechanisms may give additional levels.

Let K(w) be the continuant of a positive run string w of digits k≥1, and L(w)=∑(k+1) its marked cost. Define

    s(v)=lim_(ε↓0) limsup_(m→∞) m⁻¹ log #{w:L(w)=m, |m⁻¹ log K(w)−v|<ε},
    F(c)=sup_(2/c≤v≤log α) s(v)/(2v).

Empty speed classes have entropy −∞. The support is closed and bounded above by log α because ||Cₖ||≤α^(k+1), with maximum reached by all-three runs. This formula gives the exponent for every c>2/log α. On the high-speed interval 2/log α<c≤7.45 it can alternatively be written as the following pressure infimum:

    F(c)=inf_(θ≥0) [(c/4)β(θ)−θ/2],
    β(θ)=limsup_(m→∞) m⁻¹ log ∑_(L(w)=m) K(w)^θ.

## Norm representations, upper counting and concatenation

For a given n the number of possible X is at most r₂(n−2)r₂(n+2)=n^o(1) by the explicit two-square identities in local-quaternion-first-collision-moduli.md; r₂ counts ordered signed representations. The integral signed normal form takes an arbitrary X to a positive run word up to finitely many signed coordinate orientations, with L(w)=|X|+O(1) and K(w)≍||X||_F. The word-to-matrix and matrix-to-word endpoint ambiguities are bounded. The interval on n thus fixes log K(w)=(log N)/2+O(1), and limits the actual m to (c/4)log N+O(1). There are O(log N) choices of m. Along a subsequence maximizing their exponential size, the speeds converge to some v≥2/c, and the definition of s gives the upper bound F(c).

For a lower bound take any speed v>2/c with s(v)>0, and a large equal-cost family of blocks within ε of that speed and of entropy ≥s(v)−ε. Keep a common parity of the number of runs, appending a fixed digit to all blocks if that parity was odd. The change in cost and log continuant is O(1) per block. For positive strings u,w one has K(u)K(w)≤K(uw)≤2K(u)K(w); this follows by multiplying the two continuant matrices. Concatenating t independently chosen blocks gives distinguishable strings, since the underlying block cost is fixed. The effective speed error is O(ε+1/m), uniformly in t. The corresponding positive SL₂(ℤ) product has cost at most the summed marked cost and norm comparable to its continuant.

Take t so these products W have log norm within O(ε+1/m)log N of (log N)/2, always below the target with room for fixed factors. Restrict to one common W residue modulo q and multiply by a fixed positive matrix D to prescribe WD≡C. The argument of local-quaternion-first-collision-moduli.md tunes X=Bʲ Tᵃ W D to ||X||_F²∈[N,2N] using j divisible by ord_q B and a bounded multiple of q. The positive cone bounds there may depend on the fixed finite block alphabet; this only changes a constant. The correction cost is O((ε+1/m)log N)+O_(q,m)(1), since j accounts for just the missing logarithmic norm. Taking ε small and m large uses the strict inequality v>2/c to keep 4|X|≤c log n. For each output n there are at most n^o(1) choices of X, a bounded number of a and O(log N) possible j. Undoing the adjustments recovers W. The lower exponent tends to s(v)/(2v).

Boundary speeds v=2/c are approximated from the faster side by adding a proportion tending to zero of clean all-three blocks, whose speed is log α. The concatenation inequalities bound their speed and entropy loss. This uses c>2/log α, leaving room for the clean marker. The identical argument mixing two finite block families with prescribed time proportions proves concavity of s; approximate any two proportions by rational repetitions and let the block lengths tend to infinity. Upper semicontinuity follows from the nested neighbourhood definition and compactness. Taking a finite cover of the compact speed interval in the moment sum gives β(θ)=sup_v(s(v)+θv).

The unweighted maximum of s is log φ: the number of compositions of m into parts k+1≥2 is Fibonacci. This maximum is achieved at some speed v_*≤0.26820. The iid digit law pₖ=φ^(−k−1) has entropy per marked cost log φ, and typical log norm per cost at most ∑pₖlog||Cₖ||/∑pₖ(k+1)<0.26820, as in ../structure/congruence-counting/typical-prefixes.md. One may truncate to finite digit ranges, normalize, pass to typical blocks, and then take a convergent subsequence of speeds to obtain the stated maximum. As 2/7.45>0.26820, concavity makes s nonincreasing on all speeds ≥2/c in the indicated range. The supremum s(v)/(2v) there is attained at v=2/c. Supporting lines to this concave graph have slope −θ for θ≥0, yielding the pressure infimum.

## Exact upper and lower numerical enclosures

| c | Lower exponent | Upper exponent |
| --- | --- | --- |
| 6.75 | 0.34637 | 0.34709 |
| 6.80 | 0.47061 | 0.47141 |
| 6.81658 | 0.49913 | 0.49999 |
| 6.8192 | 0.50332 | 0.50422 |
| 6.85 | 0.54773 | 0.54871 |
| 6.90 | 0.60644 | 0.60773 |
| 7.00 | 0.69449 | 0.69657 |
| 7.30 | 0.83613 | 0.84788 |
| 7.45 | 0.86058 | 0.88799 |

For the upper endpoint insert a certified integer-degree norm pressure at the stated θ in the moment bound; equivalently a direct positive moment count of matrices of norm ≥√(N/2) suffices. For the lower endpoint select the supplied strictly positive stationary Markov law on six digits with each transition row rational, denominator one million. The verifier computes integer stationary weights by the principal cofactors of 10^6 I−(transition numerators) and checks their stationarity explicitly. If H is the entropy rate, D the mean marked cost and χ the Lyapunov growth per digit, the finite-state ergodic theorem gives typical word probability exp(−tH+o(t)), marked cost tD+o(t), and log norm tχ+o(t). For the last quantity use bounded continued-fraction windows as in entropy-many-near-earliest-moduli.md. The four- and five-past-digit bounds remain valid pointwise and their expectations now use stationary Markov cylinder probabilities. Thus s(χ/D)≥H/D. In every row the rational atanh-series and transfer checks verify strictly 2D/χ<c and H/(2χ)>the tabulated lower bound. The program verifies every upper-pressure contraction as well. For 6.81658 this places a genuine power of near-square-root exceptional levels next to the density-one signed injectivity result; the two assertions quantify different sets.
