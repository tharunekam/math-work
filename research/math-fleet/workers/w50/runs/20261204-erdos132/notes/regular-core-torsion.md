# A regular polygon inside a planar distance configuration

For a finite planar set A with n sites, R is the number of positive distances occurring on at most n unordered pairs. Suppose A contains every vertex of a regular m-gon B with m ≥ 3, and put k = n − m. The proof here is on paper. The independent computation below tests special inputs. There is no change to the verification status of the canonical Erdős 132 root.

## Cosine spectra

Represent the unit circle by complex numbers and write μ_m for the mth roots of unity. The affine cosine spectrum with parameters (a,b,α), b > 0 and |α| = 1, consists of the values a + b(αx + conjugate(α)/x), x ∈ μ_m. Compare two such spectra, with parameters (a,b,α) and (c,d,β). When (a,b) differs from (c,d), there are at most **44 ordered pairs** (x,y) giving the same value. The two orders of the roots may even differ.

Indeed the equality is a Laurent polynomial with support containing (±1,0) and (0,±1), and possibly the origin. The Newton polygon has ordinary Euclidean area 2. The main theorem of F. Beukers and C. J. Smyth, *Cyclotomic points on curves*, §4.1, applies to arbitrary complex coefficients and does not require irreducibility. Infinitely many torsion points would force a factor X^i Y^j − ω with (i,j) nonzero and ω a root of unity. A component of that factor is parametrized by X=ξt^u, Y=ηt^v, with ξ,η roots of unity, (u,v) nonzero and integral. If |u| and |v| differ, the extreme nonzero exponent contributed by the larger one cannot cancel. If |u|=|v|>0, the constant term gives a=c and cancellation of either extreme term gives b=d by absolute values. Thus no such factor exists. The bound 22 times the area gives 44. Source: https://www.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf (p. 7).

For equal affine parameters, equality of two cosines on the circle forces their unit phases to agree or be inverse. In particular, two spoke spectra from the core to sites of equal radius are identical on a common dihedral orbit, and disjoint on different orbits. Throughout, an orbit means the equivalence class under rotations by μ_m and conjugation in the symmetry group of B, intersected with the sites under consideration.

## An explicit bound on old spokes

Normalize B=μ_m. An off-center point p of radius t ≠ 1 has at most **23** spokes to B whose length is an old chord. For odd m there are at most **22**. The two affine squared-distance spectra have constant terms 2 and 1+t² and amplitudes 2 and 2t. Every old-spoke edge yields two torsion solutions distinguished by the sign of the old angle, except for the antipodal chord, which exists only for even m and intersects the circle in at most two spokes from p. Thus if E edges match, there are at least 2E−2 solutions (at least 2E for odd m). A noncore site on the unit circle gives no old spokes: an old chord from a core vertex has both endpoints in B. If the center occurs, all its core spokes have one length.

Write D=floor(m/2), U=23 (or 22 for odd m). An old length occurs on at most m internal edges. Each popular old length needs k+1 additional incidences. Discard the one possible center length. Across all remaining old lengths there are at most kU core-to-extra matches and binom(k,2) extra-extra edges. Consequently

    R ≥ D − 1 − (kU + binom(k,2))/(k+1).

If k(k+1)/2 ≤ m and some extra p is noncentral and off the unit circle, its spokes give at least ceil(m/2) distinct lengths, with at most U old. Except for the center's core-spoke length, a new distance occurs at most 2k + binom(k,2) ≤ m+k times. Discard the center exceptional value once across the disjoint old and new families. It follows that

    R ≥ m − 1 − U − (kU + binom(k,2))/(k+1).

For k=1 without a center the simple count of extra incidences can be tightened further by charging old labels with two equal-length spokes. These inequalities are conservative in finite samples.

## Uniform bound for any number of extras

Put s=max(1,ceil(k/m)), and H=1+2(s−1+2s)=6s−1. Then

    R ≥ D − [44 H(H+1)/2 + H].

Here is a proof with explicit dependence on the ratio, including k=0. Call a noncentral extra orbit small if it contains at most m/2 actual extra sites. If there are at least s small orbits, pick p_i from s distinct ones. Use s+1 length families, the D old chords and the s selected spoke spectra. Each has ≥D distinct positive members. Two distinct families share ≤44 labels by the cosine bound, or zero in the equal-radius/different-orbit case. The old family is disjoint from a noncore unit-circle orbit's spokes. Assign labels to the first family containing them, with old chords first. At least (s+1)D−44 binom(s+1,2) labels survive in total. Remove the core-to-center radius once if a center exists.

Each popular old label requires ≥k+1 edges beyond B×B. Each popular other label belongs to a selected family i, is absent from B×B, and gets ≤2|orbit_i| ≤m cross edges from B to that orbit. Hence it needs ≥k+1 further edges. Each family has at most 44k eligible cross edges, by comparing the non-own-orbit pinned spectra with the selected spectrum, or with the old chords. This counts actual core vertices because the 44 bound controls ordered coincidences. Across the disjoint families the extra-extra edge budget is binom(k,2) in total. Thus

    R ≥ (s+1)D − 44 binom(s+1,2) − 1 − [44(s+1)k + binom(k,2)]/(k+1).

Since k≤sm and D≥(m−1)/2, this gives R≥D−44 binom(s+1,2)−1−44(s+1)−s/2, which implies the displayed expression involving H for s≥1.

If there are fewer than s small orbits, there are also at most 2s large orbits, since each contains >m/2 extras and k≤sm. All noncentral sites therefore lie in at most H complete rotation cosets of regular m-gons. For any two cosets of radii r and t, including a coset paired with itself, the squared-distance spectrum has constant term r²+t² and amplitude 2rt. These agree simultaneously with 2 and 2 only if r=t=1. Every pair of cosets involving a nonunit radius thus shares at most 44 labels with the old chords. Remove their union and the ≤H center radii. Remaining old lengths occur exclusively among unit-circle sites, with each site having degree ≤2 at that length. Their multiplicity is at most the number of unit-circle sites, hence at most n. This proves the uniform bound.

In particular R≥floor(m/2)−O((1+k/m)²), with an absolute implied constant, so R≥(1/2−o(1))m if k=o(m^(3/2)). At any fixed positive regular-core density the loss from floor(m/2) is bounded independently of the size. The argument makes no restriction on the other sites. It does require an entire regular polygon; it gives no completion of the unrestricted first assertion.

## Elementary alternative and exact computation

For the comparison cos θ=a+b cos φ on angular m-grids with b>0 and (a,b)≠(0,1), each half of the φ-domain gives at most three strictly convex/concave monotone arcs of θ=acos(a+b cos φ). Up to a positive denominator the second derivative has sign of b[−ab c²+(1−a²−b²)c−ab], c=cos φ. The numerator is not the zero polynomial. Within each half the domain is an interval, and isolated endpoints are included by continuity. Scale both angles by m/(2π); the combined L¹ variation is ≤2m over both halves. Consecutive grid points within each strictly convex/concave monotone arc have distinct slopes and positive absolute coordinate increments. There are at most T(T−1)/2 possible increments with L¹ norm ≤T, and longer increments cost ≥T+1 each. With at most six starting points this bounds matches on the θ∈[0,π] branch by 6+3T(T−1)+floor(2m/(T+1)); use both θ branches when their phases are unrestricted and counting all ordered coincidences. This yields an elementary O(m^(2/3)) substitute independent of the cited torsion theorem.

The script regular-core-torsion.mjs checks p=(a+bζ^j)/d, ζ a primitive 2mth root, using prime-field screening and exact Ramanujan traces of squared complex norms. A positive trace cannot discard a true zero, since it sums squared moduli over all embeddings. Results in regular-core-torsion.json cover 21,351,010 spokes from 671 noncentral off-unit placements, with m up to 360,360. There were 1,615,340 first-embedding candidates, 834 actual old spokes, and a maximum of eight at one tested site. Sampling is a regression test for the formulas and counts, independent of the paper proof. No optimal bound of eight is claimed.
