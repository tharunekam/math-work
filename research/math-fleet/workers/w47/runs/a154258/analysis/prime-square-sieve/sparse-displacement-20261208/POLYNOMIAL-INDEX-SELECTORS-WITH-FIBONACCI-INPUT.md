# Fixed polynomial index formulas with access to both original Fibonacci values

For almost every original prime-square input in the sense of PRESBURGER-INDEX-SELECTORS-FAIL-ALMOST-EVERYWHERE.md, no successful alternative can be chosen from a fixed finite list of polynomial formulas in

    m, n, i, j, F_i, F_j,

with rational coefficients and optional floors. This includes arbitrary input-dependent switching between the finitely many pairs. Every valid positive-residual output at almost all distinct original offsets either reproduces m² or has any fixed required number K of proper prime divisors below m and an arbitrarily slowly growing cutoff L(m).

This extends the conclusion to multiplication, even when the algorithm sees both original Fibonacci terms and the exact input. The additional step is a growth argument. It proves that, except on a set of o((log X)²) supplied pairs per root, every formula capable of returning a valid index reduces to an affine formula in i,j from a fixed finite list.

## Removing the observed input and comparing all exponential scales

Use the exact identity n=m²+F_i+F_j² to substitute for n in each polynomial. Combine equal monomials before making any size comparison. For one remaining polynomial write

    T = Σ_(a,b,c) m^a F_i^b F_j^c P_(a,b,c)(i,j),

where a,b,c are nonnegative integers and the displayed coefficient polynomials are nonzero over ℚ. This representation allows all cancellations caused by the original identity, including exact zero. Work on 2≤i,j≤C log X and X<m≤2X. Introduce ξ=i log α/log X and η=j log α/log X. Both coordinates range over a fixed compact rectangle. Uniformly for i,j≥2 one has log F_i=i log α+O(1), log F_j=j log α+O(1), and log m=log X+O(1). The exponential weight of a monomial is therefore

    w_(a,b,c)(ξ,η)=a+bξ+cη.

Distinct triples have distinct affine weight functions. Their coincidences are confined to finitely many lines or empty sets. For each coefficient polynomial P of total degree e, its leading homogeneous form evaluated at (ξ/log α,η/log α) is a nonzero polynomial. Its real zero set has two-dimensional measure zero. Remove the coordinate axes, the weight ties and all these leading-form zeros. They form a compact measure-zero exceptional set after restriction to the bounding rectangle.

For precision, remove a closed small neighborhood with boundary of area zero and arbitrarily small total area around those sets. On its compact complement, away from the removed boundaries if necessary, all distinct weights are separated by a fixed positive gap, both coordinates are bounded below, and each needed leading form is bounded away from zero. Grid counting transfers the removed area to an arbitrarily small proportion of the O((log X)²) index pairs. These exclusions concern the indices alone and are uniform in the prime root.

If any monomial involves m, F_i or F_j, the unique largest weight on each remaining region is positive and bounded away from zero. Its absolute value grows as X to that weight times a power of log X, up to fixed multiplicative bounds. Every lower-weight term is smaller by a fixed power of X times at most a fixed power of log X. Consequently |T|/log X tends uniformly to infinity on this complement. If there are no such monomials, T=P(i,j) is independent of m and the Fibonacci values. A polynomial of total degree at least two again satisfies |T|/log X→∞ off the leading-form zero set. A polynomial of degree zero or one is already affine in i,j.

A valid alternative with positive residual requires both indices at least 2 and at most a fixed multiple of log X, since F_s+F_t²<n=O(X²). Rounding by less than one leaves the growth conclusion intact. For any finite list of output formulas, let the removed area tend to zero after taking the limit X→∞. Off a uniform o((log X)²) set, the only possible valid pairs are therefore among the fixed rational affine forms in i,j. Arbitrary choices from that finite list were excluded in PRESBURGER-INDEX-SELECTORS-FAIL-ALMOST-EVERYWHERE.md. The charging argument for all supplied representations and all but a vanishing fraction of original distinct offsets remains applicable.

The same proof covers a finite program made of such polynomial outputs, arbitrary branches, absolute values, minima, maxima and integer division by fixed positive constants. For fixed divisors, refine into finitely many remainder cases, so each resulting output is rational polynomial on its chosen branch. Actual algorithms using loops of unbounded length or division by input-dependent quantities can select indices outside this class. The original existence statement remains open.
