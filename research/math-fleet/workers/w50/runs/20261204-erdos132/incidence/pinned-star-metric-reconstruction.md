# Recovering the metric from one pinned star

Take any affine coordinates for the plane and express three nonparallel displacement vectors as (x,y), (u,v), (w,z). If their common squared Euclidean length is δ, the three rows (x²,xy,y²), (u²,uv,v²), (w²,wz,z²) multiply the column (a,b,c) of coefficients of the physical metric to the constant column (δ,δ,δ).

The determinant of these rows equals the product of the three pairwise two-dimensional determinants, so it is nonzero without an additional length assumption. Cramer's rule expresses each of a/δ, b/δ and c/δ as a rational function of the six displacement coordinates. Hence all three normalized coefficients belong to every subfield containing these six values. The coordinate field of other sites does not enter.

In a fixed affine frame, each pinned certificate independently recovers the same projective Gram matrix. Its coefficient ratios therefore lie in the intersection of the local fields supplied by all the certified pins. Pairwise nonparallel directions, nonzero δ, and an invertible affine frame are needed for the physical interpretation.

The division-free polynomial verification appears in finite/PinnedGramCramer.lean. finite/PinnedGramField.lean gives the field-membership statement over any field, using the exact three sample equations as hypotheses.
