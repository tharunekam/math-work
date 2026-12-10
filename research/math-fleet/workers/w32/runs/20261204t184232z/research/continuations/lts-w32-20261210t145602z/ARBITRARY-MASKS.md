# Generic arbitrary-mask obstruction for coupled Gaussian chords

This strengthens the earlier P_0 pinned theorem, which only excluded full masks containing that distinguished pin. Work first at the level of actual Laurent norm functions with independent formal circle variables r_j=e^{i theta_j}. Let P_h=r^h, Z_hk=r^h(r^k-1), h,k binary and k nonzero. Restore the common nonzero scale H_0² after evaluating. For generic CRT scalars, every distinct formal squared label among all mixed edges gives a distinct actual label, as proved in COUPLED-CHORDS.md. The following uses those functions, not algebraic independence of their Gaussian rational evaluations.

## Target pin versus arbitrary target

Fix a target Z_ab. Consider |Z_ab+Z_hk|² as an analytic function of theta in a neighborhood of zero. The degree-two homogeneous Taylor term is ((b+k) dot theta)^2, because each chord has degree-one term i times its nonnegative word dot theta. Equality of such squared labels implies (b+k) dot theta = +/- (b+k') dot theta as polynomial identity (polynomial ring is an integral domain); all vectors nonnegative and b nonzero, so k=k'. Equivalently evaluate theta along each coordinate direction and use nonnegative square roots.

For fixed k, norms of both chords depend only on b,k. The mixed inner-product term is
  8 sin(b dot theta/2) sin(k dot theta/2) cos((a+b/2-h-k/2) dot theta).
The sine product is not identically zero: take small theta with all coordinates equal and positive, since b,k nonzero. Equality of labels therefore implies equality of the two cosine functions on an open set and hence everywhere by analyticity (or compare on a line and use the trigonometric polynomial identity). Their quadratic Taylor terms then identify the cosine frequency vector up to simultaneous sign. For a fixed pin a,b and fixed k there are at most two possible h. Thus every formal squared-distance fiber of a target pin among targets has size <=2.

## Pin-target and pin-pin

For a fixed target Z_ab and a pin P_h, the norm expansion gives a fixed term 1+|Z_ab|² plus cross term
  -4 sin(b dot theta/2) sin((a+b/2-h) dot theta).
The first sine is not identically zero. Equality forces equality of the second sine functions, whose linear Taylor terms identify h exactly. Target-to-pin fibers thus have size <=1.

The constant Taylor coefficient of a target-to-target label is 0, whereas target-to-pin is 1, so these two categories cannot share a formal label at the same target pin. Every full row of a target pin has maximum formal fiber <=2. Finally for a fixed ordinary pin P_a, another pin has norm label 2+2cos((a-h) dot theta). This frequency vector is determined up to sign, giving <=2 pins per label.

## Arbitrary masks
Take arbitrary nonempty subsets A' of A, B' of -A in the generic base family. If the larger side contains any target, a target pin on the smaller side (if one exists) yields at least half the larger side's cardinality. If the smaller side contains only ordinary pins but the larger contains a target, a target pin on the larger side gives every distance to the smaller side's ordinary pins; this alone does not bound the larger size. For equal-sized masks it already suffices. In the unbalanced case with smaller side ordinary pins only, the larger size need not be bounded by this argument. More precisely: if both sides contain targets then K>=max(|A'|,|B'|)/2. If one side contains targets and the other contains only ordinary pins then K>=the number of ordinary pins on that other side. If both sides contain only ordinary pins then K>=max(|A'|,|B'|)/2. In particular for arbitrary BALANCED masks of size m in the generic base family,
  K>=m/2.
For fixed positive proportions (sizes n and n/H), the same argument gives K>=min(n,n/H)/2, which prevents the required arbitrarily small epsilon/H certificate. This does not apply to nongeneric evaluations with new norm identities, or arbitrary masks of the shifted two-copy lift.

## Exact independent arithmetic check
mask-replay.js reconstructs the common-factor and coded cases (4+3 configurations). It evaluates every target row against all pins and targets, and every ordinary-pin row against ordinary pins, checks maximum fibers and verifies no target-row category overlaps in actual squared labels. Finite data satisfy the bound in all cases, but the coded congruences alone have only been proved to force the P_0 count, not the entire generic mask theorem. The finite replay for coded cases does not establish arbitrary-mask bounds uniformly for every coded representative. The replay uses a third explicit implementation by the same worker. No new Lean verification or root acceptance.
