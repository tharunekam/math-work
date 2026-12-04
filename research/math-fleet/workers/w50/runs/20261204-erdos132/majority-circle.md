# A majority on a circle forces linearly many rare distances

For a finite planar set A let R(A) count realized positive distances with at most |A| unordered pairs. Suppose a circle contains m≥3 points of A and n=|A|. With an absolute constant C,

    R(A) ≥ m − n/2 − C m^(6/7).

In particular a circle containing (1/2+ε)n points forces at least εn−O(n^(6/7)) rare distances. If n−o(n) are concyclic, the lower bound is (1/2−o(1))n. Regular polygons show the latter coefficient cannot be increased uniformly. This proves a structured case of the two questions of Erdős and Pach. It gives no lower bound tending to infinity for arbitrary planar sets.

## Reducing to distinct distances

Write J for the total number of distinct positive distances of A. Each of the J−R(A) frequent distances occupies at least n+1 pairs. Consequently R(A)≥J−n(n−1)/(2(n+1))≥J−n/2.

Take B to be all the points of A on the chosen circle, and write m=|B|. Normalize the radius to one and express B as angular positions in the additive circle group T=ℝ/(2πℤ). Write D=B−B and h=|D|. If a difference is nonzero it gives a chord; two nonzero differences give the same chord exactly when they are equal up to sign. Thus the number of distinct positive B-chords is at least (h−1)/2. Also h≥m, since D contains a translate of B.

If A consists only of points on the circle and possibly its center, every B-chord has unordered multiplicity at most m in B: there are at most two mates per vertex for a prescribed positive chord. Only the radius can acquire additional pairs. A fixed B-vertex sees at least (m−1)/2 positive distances, so R(A)≥(m−1)/2−1, enough. In every remaining case select x∈A outside the circle and different from its center. At least m/2 distinct lengths occur from x to B, since any circle about x intersects the original circle at most twice.

We prove the stronger distinct-distance estimate J≥m−O(m^(6/7)) in this latter case.

## Periodicities of the angular difference set

If h≥2m−m^(6/7), the B-chords alone give the claimed estimate. Otherwise let H be the stabilizer {u∈T : D+u=D}, and let g=|H|. The stabilizer is finite because translation of a fixed member of D embeds it in D. Kneser's addition theorem in the abelian group T, applied to B and −B, gives h≥2m−g. Therefore

    m^(6/7) < g ≤ h < 2m.

The finite subgroup H of order g is the group of all g-th roots of unity in angular coordinates: Lagrange's theorem puts every member in the kernel of multiplication by g, which has exactly g members. The set D is a union of h/g full cosets of H. For any b in B one has B⊆b+D, so the points of B are contained in at most h/g angular grids. No assertion is made that B fills those grids.

Reference for Kneser's theorem in this generality: Xiang-dong Hou, Ka Hin Leung and Qing Xiang, A Generalization of an Addition Theorem of Kneser, Theorem 1.1; the first-page statement also appears in the abstract. https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/a/6387/files/2017/08/Kneser-167tfeu.pdf

## Overlap estimate, allowing arbitrary grid phases

Take any one of the angular grids containing B and any one of the cosets comprising D. Rotate the first by minus the polar angle of x, independently of the second. Splitting each grid into its two semicircles and reflecting into [0,π] gives at most two arithmetic progressions of common step δ=2π/g per grid. Any partial lists can be enlarged to the corresponding full half-grid for an upper bound.

For a pinned angle θ and a chord angle φ in such a pair of monotone progressions, equality of squared lengths gives

    cos φ = (1−s²)/2 + s cos θ,      s=|x|>0, s≠1.

As proved in regular-polygon.md, the number of matches of two such lists is at most 1+2L²+g/(L+1) for every integer 1≤L<g/2. The proof uses only the index spans (each at most floor(g/2)), the common step, and strict monotonicity on [0,π]. It permits arbitrary independent initial phases. Taking L of order g^(1/3) bounds the intersection by O(g^(2/3)); bounded g is absorbed in the constant. Summing over at most 4(h/g)² list pairs shows that the intersection between the set of B-chords and the set of distances from x to B has size at most

    O((h/g)² g^(2/3)) = O(m²/g^(4/3)) = O(m^(6/7)).

Counting the union yields J≥(h−1)/2 + m/2 − O(m^(6/7)) ≥ m−O(m^(6/7)). The initial pair count finishes the proof.

## Verification boundary

This is a conventional proof using the classical Kneser theorem. ChordSpectrum.lean isolates the polynomial elimination and trigonometric identity behind the overlap estimate. A complete Lean formalization would also require the grid counts, Kneser instantiated on the circle group, the angular representation, and the map to the canonical pairMultiplicity and rareDistances. The unrestricted root remains IN_PROGRESS.
