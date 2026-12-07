# What a positive-density counterexample would force

There is an absolute σ>0 with the following consequence of the mixed-curve argument in deletion/CUBIC-CORRESPONDENCES.md and the growing-cover estimate in REAL-CURVES.md. If S ranges through arbitrarily large n-point five-free real planar sets with t₄(S)≥δn² for some fixed δ>0, then for each sufficiently large such S there is a subset R⊆S for which

- |R| ≥ sqrt(3δ/2) n,
- R determines at least δn²/2 unordered collinear triples,
- every real curve of degree at most three contains at most O_δ(|R|^(1−σ)) points of R.

This is a deduction in the mathematical proof notes. The entire geometric implication has not been kernel-checked. It does not assume Green's cubic concentration conjecture.

## Removing the concentrated part

Use the uniform mixed-incidence saving η>0 from the cubic correspondence argument and take σ=min(1/9,η/4). As long as a real curve of degree at most three contains at least n^(1−σ) of the remaining points, remove **all** remaining points on that curve. At most k≤n^σ curves are selected, and all selected curves avoid the final remainder R. This construction gives the third conclusion first with n in place of |R|.

The four-point lines lying entirely in the removed set U satisfy

    O(k^(9/7) n^(12/7)+kn) = o(n²).

Indeed U is five-free and all its points lie on k curves of degree at most three. Apply REAL-CURVES.md to U with zero outliers and replace |U| by n. The lines all of whose four points lie in U are four-point lines of U. The choice σ≤1/9 is strictly below the threshold 2/9.

A selected real polynomial has at most three irreducible complex components. Linear components contain O(1) original points. Nonreal components that are not defined over the reals have their real points on the intersection with their conjugates, which is bounded uniformly by Bézout. The total of O(k) such points accounts for O(kn) four-point lines. Assign each other point of U to one of its real-defined nonlinear irreducible components.

Any remaining four-point line meeting R but having at least two covered points can be charged to two assigned covered endpoints and one exterior center in R. A given triple of distinct points is on at most one such line. There are at most (3k)² ordered pairs of component labels. The mixed-curve estimate gives O(n^(2−η)) triples for each pair, uniformly over the actual equations. Summation costs O(k²n^(2−η))=O(n^(2−η/2)). This is the step that requires a bound uniform over arbitrary exterior points; applying an outlier bound O(n|R|) would lose the conclusion.

The uncovered four-point lines each have at least three points in R. Selecting one unordered triple from each yields distinct triples. For sufficiently large n (depending on δ) all preceding error terms together are at most δn²/2. It follows that Tri(R)≥δn²/2. Each pair in R can participate in at most two collinear triples because S is five-free. Hence 3Tri(R)≤2 binom(|R|,2)≤|R|², giving the asserted size of R and allowing n in the curve threshold to be replaced by O_δ(|R|).

## The remaining mathematical obligation

It would suffice to show that every r-point five-free real planar set with quadratically many collinear triples has some cubic carrying more than C_δ r^(1−σ) points for every fixed C_δ and sufficiently large r. For example, a lower bound c_δ r^(1−σ') with any fixed 0≤σ'<σ would suffice. Green's positive-proportion conjecture would supply this with σ'=0. Establishing even the required weaker concentration for arbitrary real configurations remains open in this work. The extracted R has many collinear triples; the construction does not assert that its four-line density stays positive.

## Quantitative refinement

The uniform weighted incidence estimate now gives an explicit scale. For every fixed h with 0<h<1/8, one can take a residual set R of size r comparable to n with at least (δ−o_h(1))n² collinear triples and at most O_{δ,h}(r^(7/8+h)) points on any cubic. The constant is uniform over the cubic. The proof uses a four-dimensional algebraic family for the composed chord correspondences and a separate weighted conic estimate. See [the parameter-family proof](deletion/CUBIC-PARAMETERS.md) and [the full coefficient-space estimate](deletion/CUBIC-EXPONENT.md). Preceding qualitative statements remain valid. In particular, an inverse theorem forcing at least c_δ r^α points on some cubic for one fixed α>7/8 in every such triple-rich set would suffice. This argument leaves that inverse theorem open.
