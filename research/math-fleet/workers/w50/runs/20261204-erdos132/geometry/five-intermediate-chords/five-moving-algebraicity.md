# Algebraicity on every moving five-chord terminal

The five-pin angular cover for exactly five internal chords has eleven isolated models and six one-parameter terminals. Each isolated model has been excluded at order 17. Each one-parameter terminal now forces its moving phase to be algebraic in any remaining counterexample with at least 17 sites and at most eight distances. The 14 previously separated singular torsion hosts have also been excluded.

Suppose the parameter is transcendental. Normalize the original circle to unit radius and write the split coordinates of a pin as (a,1/a). Over the Laurent function field of the phase with coefficients in the h-th cyclotomic field, enumerate all intersections of (1) two old-radius circles with distinct centers among the pins, and (2) a pin bisector and an old-radius circle about any pin. The center is separately allowed. A template gives a linear equation uX+vY=w and the circle (X-a)(Y-b)=H, with b=1/a. Elimination of Y gives a quadratic for X. Every off-bisector observer has five distinct spokes, hence at least two old ones, and occurs in this bank. A noncentral missing observer lies on a bisector and has zero old spokes. Its projections have exactly three distinct values, since a noncentral line of projection can contain at most two pins at one level.

Specialize the phase to 37 modulo 65,521. All six residue computations retain distinct pins, named old labels, and axes. Every nonzero quadratic discriminant stays nonzero. Both signed roots of each quadratic are enumerated in the quadratic extension of the residue field. A nonconstant generic branch can be deleted as lying on the original circle only when its exact pin and chord phases satisfy the defining affine line identically. For each potential duplicate of two quadratic templates, the exact two affine lines and the difference of their circle equations reduce the decision to either the same quadratic system or a rational intersection. In the latter case the signed point, both linear conditions, and the norm are checked symbolically. Any unresolved collision retains both rows. This ensures that all compatible size constraints on distinct original points are safely included after simultaneous specialization.

At most three new spoke values remain after the five old ones. In the residue graph, every observer introducing three new values fixes the entire palette. Enumerate these triples, then test every pair of retained points. A separate dynamic search also includes subsets composed entirely of observers with at most two individually new values, including palettes completed solely by observer-observer edges. The bound includes the five marked pins and permits the center.

For a missing observer on a three-level bisector, its unordered triple of squared spokes must be precisely the three new ambient distances. With signed coordinate r along the axis and projection levels b_i, its values are 1+Nr²−2rb_i for fixed N>0. The centered sum of squares determines r². Two distinct signed coordinates on the same axis thus have opposite signs; equality of the whole triple then requires the set of three projection levels to be its own negative. These axes admit at most two noncentral missing sites. All other such axes admit at most one. Two axes supporting missing sites have affinely equivalent projection triples, by subtracting two pairs of spoke equations. Cross multiplication over the Laurent field tests this last condition for each of the six possible permutations. The following bounds apply to the transcendental stratum.

| Terminal | Maximum calibrated size including pins and optional center | Additional sites on all uncalibrated axes | Total |
| ---: | ---: | ---: | ---: |
| 0 | 8 | 1 | 9 |
| 3 | 7 | 1 | 8 |
| 4 | 7 | 1 | 8 |
| 5 | 7 | 1 | 8 |
| 6 | 7 | 2 | 9 |
| 7 | 7 | 2 | 9 |

These calculations assume there are exactly five marked sites on their circle. The independent six-concyclic theorem supplies that reduction for the counterexample search. No cap on collinear sites is needed for the displayed generic bounds. All special algebraic phase values outside the separate singular-host census still require grading. The source files are `moving-pin-ring.js`, `generic-moving-bank.js`, and `generic-five-grade.js`. The exact results are saved in `five-moving-generic.json`.
