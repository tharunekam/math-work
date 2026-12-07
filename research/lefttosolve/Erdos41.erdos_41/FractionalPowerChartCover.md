# A rank distribution excluding every bounded fractional cover by power charts

Fix a nondecreasing integer rank deadline f with limsup n/log(2+f(n))=∞, for example f(n)=D n³ for any fixed D. For every ε>0 there is a single probability distribution w of finite support on positive rank positions, with rational weights, such that the following holds uniformly. Choose any strictly increasing finite nonnegative integer row satisfying a_i≤f(i) through the last supported rank. Choose any power chart of ratio degree at least three over any field, and mark any ranks whose sites hit projectively distinct points of that chart. Then the total w-weight of the marked ranks is <ε. The same w works for every row, field, field size, chart, admissible generator and translation. The row itself need not be B₃.

The distribution can be supported beyond any prescribed rank and can be taken as a finite convex mixture of uniform measures on rank intervals (N/2,N]. For a cubic deadline these N may all be chosen from any prescribed unbounded sequence of dyadic cutoffs. This is stronger than bounding the initial depth of a row lying entirely on one chart: even a *fractional* covering of all ranks by many partly overlapping charts must have arbitrarily large total weight.

## Compactness of hit patterns

Use the projective power charts and local-realizability result in [UniformPowerChartDepth.md](UniformPowerChartDepth.md) and [PowerChartGeometricSpectrum.md](PowerChartGeometricSpectrum.md). A power chart consists of powers on a two-dimensional linear space over a ground field, and two recorded powers represent different projective sites. The quotient of two independent line elements must have degree at least three. The cited results show that any infinite exponent set whose finite subsets are realized in such charts is contained, after translation, in a hit set with O(log(2+X)) points through X. The implied constant may depend on the infinite set. The earlier proof handles finite fields of varying characteristics and nonprimitive steps, and uses distinct projective positions in passing to its infinite limit.

Form the compact space K obtained by closing in {0,1}^N all finite rank masks furnished by a single admissible finite row and chart, putting zero past the end of the row. For every S∈K with infinitely many marked ranks there is one increasing infinite row satisfying the deadline such that the exponents at its marked ranks are locally realizable. To see this, choose approximating masks agreeing on successively longer initial segments. Their row lengths tend to infinity since S has unbounded marked ranks. Each rank value belongs to a fixed finite set. A diagonal subsequence fixes all of them eventually, while any finite list of marked positions continues to occur in one chart with distinct projective points. It follows that

    |S∩[1,N]| ≤ C_S log(2+f(N)).

Finite masks satisfy this estimate after adjusting their constant for f≥1. Take any sequence N_j→∞ such that log(2+f(N_j))/N_j→0, beyond twice the prescribed starting rank. Let h_j(S) be the fraction of marked ranks in (floor(N_j/2),N_j]. Each h_j is continuous on K, between 0 and 1, and tends to zero pointwise.

## Why one mixture works for all rows and all charts

For any probability measure μ on K, bounded convergence gives ∫h_j dμ→0. Fix e=ε/2. There must be a finite initial list h_1,…,h_m for which no probability measure on K has every expectation at least e: otherwise the nested nonempty compact sets of such measures would have a common member, contradicting convergence. Compactness here may also be seen by diagonalizing all binary cylinder probabilities.

The m functions depend on finitely many ranks, so the possible vectors (h_1(S),…,h_m(S)) form a finite set. Finite matrix-game duality yields nonnegative weights λ_j summing to one such that sup_S Σλ_j h_j(S)<e. Indeed the dual game maximizes, over distributions on these finitely many column types, the minimum expected coordinate; it has maximum <e by the preceding step and attainment. Approximate λ by rational simplex weights closely enough that the supremum stays below ε. Distribute each λ_j uniformly over its rank interval and add the contributions to obtain w. This step needs no uniform bound on C_S and does not assert that one predetermined late interval has uniformly small hit count.

For a given row, assign any family of charts nonnegative cover weights b_C. If every supported rank has total coverage at least one (counting only projectively distinct selected hits within each chart), then

    1 ≤ Σ_i w_i Σ_{C covering i} b_C ≤ ε Σ_C b_C.

The same assertion for a cover of weight-α of the ranks has α in place of 1. In particular, for every fixed cover budget and positive target fraction there is a finite weighted obstruction independent of the physical sites. This is a non-effective conclusion; the compactness argument gives no small bound on the last required rank. There is no established theorem giving bounded fractional chart coverage for a general finite B₃ row. That is the missing premise for using this obstruction to settle the unrestricted Erdős problem.
