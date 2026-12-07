# A reflection bound for the scaling of a near-natural band permutation

Let D be the path distance matrix at n sites, A its relabelling by a permutation f of the n−1 distances, and L=∑(f(d)−d)². At n=26 the energy threshold for log(per A/per D) ≥ L/(256n²) falls to 124. At n=30 it is 164, and at n=45 it is 366. All inequalities include their endpoint. The table covers every order from 21 through 57. Its only previous numeric inputs are the global .55 n² cutoff and the certified common upper bound 1.198 for the natural normalized permanent in this order range.

Use the definitions in finite-box-scales.md. Let xᵢ=nvᵢ, with θ≤xᵢ≤C, ∑xᵢ=n. For the symmetric positive diagonal scaling u of A, uniqueness and simultaneous reversal of the row and column indices imply xᵢ=x_{n−1−i}. Indices here start at zero. The uniform case cannot occur at n≥3: equal scales require equal row sums, whereas the first two unscaled row sums differ by f(1)−f(n−1)≠0.

## The natural row at the same scaling

Put m=n−1 and write bᵢ=∑ⱼ |j−i|xⱼ. Reflection gives b₀=nm/2 exactly. For h=min(i,m−i), the difference b₀−b_h is the sum for t=1,…,h of n−2∑_{j<t}xⱼ. This summand is also the mass of the middle n−2t sites. Its lower bound is the larger of n−2tC and (n−2t)θ. Its upper bound is the smaller of n−2tθ and (n−2t)C. These give two explicit bounds for bᵢ with the same scaling as A.

## The row perturbation

Write e_d=f(d)−d. At i write w_d=∑_{|i−j|=d}xⱼ for d=1,…,m; empty bins have weight zero. Since ∑e_d=0 and ∑e_d²≤B in the current energy range,
`|∑e_d w_d|² ≤ B(∑w_d²−(∑w_d)²/m).`
The sum of the positive-distance weights is n−xᵢ≥n−C. The following computes an upper bound for ∑w_d². Fill the n site masses from the top to get a nonincreasing list X, consisting of entries C, at most one intermediate entry, and entries θ, with sum n. Pair the first 2h entries consecutively into the h bins of capacity two, assign the next n−1−2h entries to single bins, and omit the last site. The sum of the squares of these bin weights is an upper bound. For a proof, order the actual bin weights by decreasing mass. The first t bins contain at most the sum of the t largest bin capacities in sites. Their total is at most the sum of that many largest entries of X, attained simultaneously by the proposed filling. Thus its decreasing bin vector weakly majorizes the actual one. For nonnegative entries this implies domination of sums of squares, for example by writing y² as twice the integral of (y−s)₊ over s≥0. The argument allows arbitrary real masses and uses reflection only in the natural row bounds.

Add and subtract the resulting outward-rounded square root to bound the unnormalized A-row at the same x. Intersect with the sorted label envelopes and uniform row-sum estimates from conditioned-row-scales.md. Incorporate the harmonic lower bound on t, the mean-distance box lower bound, the maximum-mass site and the normalization update exactly as there. The checker partitions 1≤max xᵢ≤4 into 300 closed cells and repeats at most 20 updates in each cell. Real-valued row bounds and all integer rounding directions are explicit in the source.

## Covering every energy above the new threshold

Start with the least even integer E≥.55n². The published global comparison applies to all L≥E. For L≤B=E−2 the calculation yields S≤(n min uᵢ)², hence log(per A/per D)≥SL/n²−log(1.198). The polynomial of degree eight obtained by truncating exp from below certifies a sufficient even energy T for this comparison to exceed L/(256n²). Therefore the global threshold may be replaced by min(T,E). Iterate; stopping at any time preserves coverage. No permutation has odd L. The independent replay recomputes the entire sequence of cells from the actual distance multiplicities, fills the centered mass directly for the pair bound, and evaluates the Taylor sum as an integer polynomial at both T and T−2.

Use `node reflection-scale.js 26` to regenerate one row and `node replay-reflection-scales.js` to check the complete panel. The registered theorem still requires an unrestricted comparison at every order and an accepted Lean proof.
