# Entropy and quantitative Haar convergence for finite affine matchings

Let F be a finite integer B_h row of N sites and diameter V. Let d≥2 be integral, let b,λ∈R with λ≠0, and put U=(X−b/(d−1))/λ for X uniform on F. Write φ(k)=E exp(2πikU). A partial bijection on F may omit a fraction δ and obey |dU−U′−z|≤ε on its edges for integers z, with any alphabet. Define

    B = h!(hV+|λ|+1)/N^h .

For every nonzero integer k and every J≥1 with |k|d^(J−1)≤|λ|/2,

    |φ(k)| ≤ 2(J−1)δ + 2π|k|ε(d^(J−1)−1)/(d−1)
             + (π² log(B)/J)^(1/(2h)).                      (1)

No assumption on the distribution of the omitted sources or destinations is needed. In particular this treats approximate lattice labels as well as exact labels. If exact edges use at least two distinct integer digits and V≤D N^h, then |λ|≤(d+1)V and B≤h!((h+d+1)D+1). In the large-row regime |λ|→∞, fixed k, optimizing J in (1) gives |φ(k)| ≲_(h,d) (δ log(2+D))^(1/(2h+1)) for exact matches with positive δ and enough frequency range. Equation (1) specifies the finite cutoff even when δ itself varies with N.

## A dissociated-frequency entropy estimate

The modular weighted B₃ version of the Riesz argument is in [ExponentialDigitalBias.md](ExponentialDigitalBias.md) and [DissociatedSpectrum.md](DissociatedSpectrum.md). Real jitter supplies the corresponding bound at an arbitrary nonintegral moving lattice scale here. The transport estimate then converts this frequency budget into a pointwise convergence rate for the matching.

Write S as the sum of h independent copies of U. Independently add uniform noise of width 1/|λ| centered at zero and project the result to the circle. Before projection, the intervals assigned to different integer h-sums have disjoint interiors. Each integer h-sum has at most h! ordered representations, so the density in physical coordinates U is at most h!|λ|/N^h on an interval of length (hV+1)/|λ|. After wrapping, the circle density f is at most B. Necessarily B≥1. Its relative entropy from Haar satisfies ∫ f log f≤log B.

If t_j=kd^j for j=0,…,J−1, these nonzero frequencies are dissociated: no nonempty signed sum with coefficients in {−1,0,1} vanishes because the largest power exceeds the sum of all smaller powers. Let u_j=∫ exp(2πit_jx) f(x)dx and let

    R(x) = ∏_j (1+ Re(conj(u_j) exp(2πit_jx))/2).

Every factor is ≥1/2, and the dissociation makes ∫R=1. Nonnegativity of the relative entropy ∫ f log(f/R) gives ∫ f log R≤log B. Since log(1+s)≥s−s² for |s|≤1/2, each factor contributes at least |u_j|²/4 to this last expectation. Therefore Σ_j |u_j|²≤4 log B.

The noise multiplies the h-sum Fourier transform φ(t_j)^h by sinc(πt_j/|λ|), whose absolute value is ≥2/π in the specified frequency range. We obtain the finite estimate

    Σ_(j<J) |φ(kd^j)|^(2h) ≤ π² log B.                      (2)

More generally the same bound holds for every dissociated set of distinct integer frequencies in [−|λ|/2,|λ|/2]. It depends only on ordinary h-sum uniqueness and diameter. It is logarithmic in the price, improving the linear dependence from direct Parseval. There is no stationarity assumption in (2).

## Transport and ordinary digit words

Complete the partial bijection to any permutation of the finite row. The two uniform marginals coincide. For integer t its true edges contribute at most 2π|t|ε to |φ(dt)−φ(t)| and all other edges at most 2δ. Telescoping gives the first two terms of (1) as an upper bound for |φ(kd^j)−φ(k)| whenever j<J. At least one value |φ(kd^j)| is at most the final term by (2), proving (1).

For an exact total matching (δ=ε=0), if |λ| is of order N^h and D is bounded, (1) gives |φ(k)|=O((log N)^(−1/(2h))) uniformly over 0<|k|≤|λ|^(1/2). The Erdős–Turán discrepancy inequality, using a cutoff of order (log N)^(1/(2h)), gives ordinary circle interval discrepancy O((1+log log N)/(log N)^(1/(2h))). More generally choose K≥2 and J with Kd^(J−1)≤|λ|/2. The discrepancy is at most an absolute constant times 1/K plus (1+log K) times the right-hand side of (1) with |k| replaced by K. Under the diameter bound, |λ|≳_(h,d,Z) N^h holds for asymptotically complete matchings with a fixed bounded digit alphabet at each fixed D, either by the surviving-prefix concentration argument in [EffectiveTwoLabelDeficit.md](EffectiveTwoLabelDeficit.md) with width max Z−min Z, or directly from the stated scale in a given construction.

In the canonical interval model U∈[0,1), dU−U′ is a standard digit at each genuine exact edge. For a word w of length t, the normalized number of sites beginning a true occurrence differs from d^(−t) by at most the interval-discrepancy bound plus tδ. Indeed every t-step survivor's word is its standard half-open cylinder, and at most tδN sites fail to survive. This last claim uses the canonical interval model; the Fourier and discrepancy bounds hold on arbitrary real lifts. The result quantitatively controls the finite Frobenius profiles of [MinimumCubicDilate.md](MinimumCubicDilate.md). It leaves the unrestricted infinite Erdős 41 root open.

