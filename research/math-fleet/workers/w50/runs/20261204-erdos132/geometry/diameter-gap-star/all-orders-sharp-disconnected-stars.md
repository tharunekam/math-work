# All sharp disconnected two-star diameter graphs

For a finite planar point set write D for its diameter, normalize its second distance to 1, let d be its number of diameter pairs, and let m be its number of unit pairs. Suppose the diameter graph on its nonisolated vertices is the disjoint union of two stars, and d+m=n+8. Then the set has two distinct distances each occurring at most n times. In particular this settles every instance of two disconnected stars with exactly seven diameter edges: if the unit class is frequent, the two-cover inequality forces equality.

The previous unrestricted diameter-ratio result covers D≥√2. For 1<D<√2 the [short proper-leaf bound](short-proper-leaves-sharp-stars.md) gives a realized subunit distance of multiplicity at most 29, hence covers n≥29. For n≤28 it suffices to find fourteen distinct distances. At n≤27 thirteen frequent colors exceed the available pairs, and at n=28 those colors and at least four diameter pairs need 381>378. Fewer than two proper leaves at a hub cannot realize sharpness, by the short-arc extremal counting in [the sharp two-cover reduction](sharp-two-cover-finite-cutoffs.md). The [symmetric low angles](symmetric-sharp-stars-seventeen-lengths.md) are already settled. We prove the fourteen-distance assertion for all remaining real parameters.

## Occupied sites and parameters

Use the [two-trapezoid coordinates](seven-diameters-two-disjoint-stars.md) with hubs a,c, high leaves u,v, low leaves b,d₀, and the [occupied axial switches](seven-diameters-finite-cutoff.md) x,y. The [two additional occupied switches](general-low-high-switches.md) are z from the unit circles about b,v and z′ from the circles about d₀,u. All ten are genuine sites. In particular z,z′ are transverse switches strictly interior to the four other defining disks; their incident disk pairs distinguish them from x,y and one another.

Put k=tan(λ/2)/√3, T=tan(θ₀/2)/√3, and w=(D−1)/(D+1). The physical parameter domain satisfies

    (√2−1)/√3 < k < 1/3,       w/(3k) < T < k,
    tan(φ₀/2)/√3=w/(3T),       T² ≠ w/3.

These inequalities follow from 1<D<√2, the two strictly lower leaves, and the previously solved mirror-equality case. Distances are unchanged by interchanging the stars and reflecting the frame. In the combinatorial final test we may therefore take θ₀>φ₀.

The sixteen original squared-length rows are specified in [the polynomial construction](sharp-stars-finite-algebraic-ratios.md). They consist of 1,D², the four axial quantities ay²,xu²,xy²,uv² and the ten squared targets from b and the reflected d₀ to c,x,u,v,y. Excluding 1,D² leaves fourteen **short** rows. The earlier strict-order proof treats the eight nonaxial leaf rows. The two low-leaf distances to y are strictly below one by the axial-switch proof, and ay, xy are below one as well. Thus 1,D² use distinct colors absent from the fourteen rows. If the eight old points have ≤13 lengths, there are at least three independent equality edges among the fourteen short rows: choose a spanning forest in their color classes.

The checker also forms squared lengths directly from all ten coordinates. For example, in ordinary coordinates the additional first switch is

    z=(1−√((4−|b−v|²)/(4D²−|b−v|²)))(b+v)/2.

The second is obtained by swapping the low angles and reflecting. All ranges share the same positive squared scale L² from the polynomial construction.

## The interval partition

The [complete checker](sharp-stars-all-orders.mjs) first evaluates the sixteen rows and the full ten-point distances on closed dyadic boxes. Addition, multiplication, division by positive intervals, and integer square root give outward bounds at scale 2⁷². A greedy endpoint sort proves fourteen strictly positive disjoint squared-distance intervals whenever that count is available. If a denominator is not yet known positive on a coarse box, that box is subdivided or retained. Genuine site triples incur no zero-length assumption in this step.

The initial range [23/100,1/3] contains every physical k. After the coarse partition, the only undecided boxes lie in the rational bands

    2391/10000 ≤ k ≤ 2394/10000,       3304/10000 ≤ k ≤ 3334/10000.

The [replay](sharp-stars-all-orders-replay.json) records the exact dyadic bounds, fine boxes, and rank counts. For the finer partition the checker also considers each of the 91 pair comparisons of the fourteen short rows. Its polynomial in T over Z[k,S] is the original reduced difference F, with S² the fixed degree-eight radicand. A physical equality requires both F and its rational polynomial norm to vanish. Polynomial contents removed before interval testing are verified to have no physical zero in either band, using the sign certificates below. Translating the k polynomial about 6/25 or 1/3 before interval evaluation limits cancellation. A comparison is retained only if its direct distance intervals overlap and both its polynomial enclosures contain zero. When the complete possible-equality graph causes at most two independent identifications, fourteen total distances are already forced.

## Finishing the endpoint bands

For each remaining box the checker records the possible equalities. There are 163 different graphs. The angular and within-leaf inequalities from [the lower-order proof](sharp-stars-ten-distances.md), together with ay<xy and the chosen orientation, remove impossible edges and impossible forests. No forest is removed unless it contains a cycle of asserted strict inequalities after equality classes are identified, or its three equality edges themselves are dependent.

The resulting union contains 9,302 potentially feasible three-edge forests. A deterministic cover chooses 481 pairs of edges so that every forest contains a selected pair. The finite-field gcd check at (k,S)=(2,113) modulo 1009 is used only to select candidate pairs; the decisive verification reconstructs every selected resultant exactly over the integer quadratic coefficient ring. For each pair F,G compute Res_T(F,G) by a fraction-free Sylvester determinant, take its quadratic norm down to Z[k], and remove only factors whose real zeros are outside the physical open domain or are the excluded physical endpoints. The original norm degree is at most 176.

On each of the two displayed rational bands, the remaining univariate polynomial P has no zero. The independent sign check makes the substitution

    k=(a+bU)/(d(1+U)),     U≥0,

where a/d and b/d are the band's endpoints, and multiplies by (d(1+U))^deg(P). For **all 962 checks**, the resulting nonzero integer coefficients have one sign and both endpoint evaluations are nonzero. Consequently no real k in either band can realize a selected pair of equalities. Every three-edge forest was hit, so thirteen or fewer distances are impossible.

Run `node sharp-stars-all-orders.mjs` alongside the two imported checker sources and compare stdout to the recorded JSON. The receipt includes all selected comparison indices, original and stripped norm degrees and sign counts. This is an integer-arithmetic and Euclidean geometric proof of the specified sharp two-star family. The exact small-circle middle-contact Lean source is separate; the full elimination has not been graded by the Lean kernel.
