# Robust obstruction to affine deformations

Let T be a real affine map on the Euclidean plane whose linear part has unequal column norms or nonorthogonal columns. For a finite configuration A, count a broken pair (o,d) once when there are two original neighbors of o at distance d whose distances from T(o) become unequal after applying T. If R is the usual rare-distance count, then

    |A| ≤ 4(R+1) + 5 · number of broken pinned pairs.

A certified pin gives three equal Euclidean displacements in different unoriented directions. Its two independent quadratic comparison rows force any form respecting these three lengths to be scalar. The pullback of Euclidean squared distance by T is nonscalar, hence at least one of these comparisons breaks at this very center and radius. Applying the linear pinned-incidence estimate proves the bound. The coefficient statement includes singular nonscalar affine maps.

It follows that if n>4(R+1), an affine map preserving all equal distances compared at the same center must have orthogonal columns of equal norm. If it is nonsingular, it is a Euclidean similarity. The threshold bounds the number of centered comparisons and imposes no preservation condition on equal lengths of disjoint edges across different centers. An affine similarity preserves all these equalities.

The exact Euclidean formulas are in incidence/PinnedAffineRigidity.lean, following the measure identity from incidence/AffineEqualityRigidity.lean. The terminal-distance checker supplies the prerequisites; no signed-direction or subfield theorem is logically needed here.
