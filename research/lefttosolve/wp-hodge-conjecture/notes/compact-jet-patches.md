# Compact chart patches for stable regular hyperplanes

Status: paper-level integration and staged generic Lean lemmas; no native verdict. Base 8bae3e2c099d7119bfa9c7fbd551ceb4fa1f9d60.

The preceding openness argument used intrinsic agreement of singular jets on overlaps and subsequences of projective points. Neither is necessary for selecting a *sufficient* open dense set of good coefficients. This alternative avoids having to first formalize holomorphic transition laws for the entire singular incidence locus.

## Finite compact patches, inside normalized domains

At each P in compact registered X choose a registered chart with parameter p, a nonzero homogeneous denominator j at p, and the open domain U' = U ∩ {z_j ≠ 0}. There is r>0 with closed ball K=closedBall(p,r) contained in U'; for example choose an open ball of radius 2r in U'. The chart homeomorphism maps the open ball of radius r onto a relatively open neighborhood O_P of P in X, with O_P contained in the image of K. Finite subcover yields finitely many such patches. This also works for dimension zero. The closed balls lie strictly inside the relevant open domains, so the normalized lift and its complex derivatives are continuous on K. It is not enough to take the closure of an arbitrary normalized domain: denominators could vanish on its boundary.

For each chosen patch define the continuous jet test on coefficient × K by

    F(c,t) = (sum_i c_i q_i(t), (sum_i c_i D_l q_i(t))_l).

Here continuity is required only on the subtype K, not on the ambient chart space where q may be singular. Equivalently take the compact tube over K regarded as a compact subset of the open-domain subtype U'. The projection of F^{-1}(0) to coefficient space is closed by the compact tube lemma applied to its open complement. Intersect the finitely many open no-zero conditions. The resulting set G is open; any c in G is regular at every point of the variety, because some selected patch covers the point, and on it a zero forces a nonzero derivative in a genuine registered chart. This sufficient condition does not require proving that the bad set defined using all possible charts is equal to the union of the selected tests.

## Density and detector compatibility

For every selected patch, the augmented homogeneous jet rank argument gives a full-row-rank coefficient matrix at every t. Each singular test on that patch is contained in the union of the lower-dimensional images obtained on its finite minor loci, restricted to the original open normalized domain. The existing null-image reduction therefore makes each projected bad set null (conditional on the outstanding rank/minor and differentiable inverse-block adapters); the finite union is null. Consequently G is dense as well as open. If X is empty, the empty patch family gives the whole coefficient space; one can separately intersect with the nonzero coefficient locus if needed. The earlier compact detector avoidance theorem permits selecting c in G while preserving all tail detector rows. Gaussian-rational coefficients can also meet the nonempty open intersection.

The generic Lean module supplies a compact-patch nonzero test, a finite patch cover selection lemma and finite openness. To instantiate it with locally continuous jets, use the open-domain subtype as B; for different domains in a finite family one may instead apply the first lemma individually and take a finite intersection (or use the finite disjoint union of the compact patch subtypes). The actual normalized chart restriction, subtype compactness adapter, minor parametrization and null-image integration are not formalized in this checkpoint. No divisor realization, period comparison, H1 or H2 acceptance follows. Active checker inputs are not changed.

Source dependencies: W863DetectorOpen 13d5eb0531cdb0d85e38eb5b1c4d3980338d619b; W863FiniteJetAtlas 0b727df18af5a6b64458836c1d16d773c93dc172; W863HomogeneousJetRank 341ed90741251c27251c61b390038c6b92ea3aff. The staged code is not natively checked.
