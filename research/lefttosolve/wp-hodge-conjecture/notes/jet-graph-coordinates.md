# R2.H1: graph coordinates eliminate the jet minor inverse

Paper-level reduction plus a staged algebraic Lean adapter, not kernel verified. This follows jet-incidence-smooth-divisors.md and W863LowerDimensionalImage.lean. It uses the complex inverse function theorem for local coordinates in place of constructing and differentiating a parameter-dependent matrix inverse.

Let the very ample embedding be given in a nonvanishing section frame by ratios f_i, with the frame ratio 1. The differential of the affine embedding has rank d. At any point choose d of the affine ratios whose differential is invertible. The complex inverse function theorem makes those ratios themselves local coordinates z on a smaller open patch; translations are unnecessary. Reorder coefficients into the frame coefficient c, the d chosen coordinates v_l, and the m=N-d-1 remaining coefficients b_i. The section in the frame is

    s(z) = c + sum_l v_l z_l + sum_i b_i F_i(z).

Its zero and derivative equations are equivalent to

    v_l = -sum_i b_i partial_l F_i(z),
    c = -(sum_l v_l z_l + sum_i b_i F_i(z)).

Thus the bad coefficient chart has no division or matrix inverse; it is polynomial in z, b, the remaining analytic functions, and their first derivatives. In particular the graph map (z,b) -> (c,v,b) is real C^1 because each F_i is holomorphic. Its domain is open in C^(d+m) and its codomain has dimension 1+d+m. The finite coordinate reorderings are complex linear, and the lower-dimensional null-image criterion applies after the usual product coordinate equivalences. The zero-dimensional and m=0 cases need no exceptional formula: empty sums vanish. Selecting a countable subcover of the manifold gives a null union of all bad coefficient vectors; choose outside it. The complex implicit function theorem then gives transverse smooth divisors as before.

The staged W863JetGraph.lean encodes the algebraic jet equations and their exact image characterization for arbitrary values z, F and derivative matrix D. It does not yet prove the differential identity for actual sections, smoothness of the parameter map, the finite-product coordinate transport, or the countable image-null conclusion. No claim of a native theorem verdict or measured dependency savings. Actual eventual very ampleness, analytic scheme comparison, inverse and implicit function theorems, Chern/cap/PD and the other H1 geometric and period obligations remain. Active checker inputs are unchanged.

Observation: the existing staged W863LowerDimensionalImage.lean imports OMAReductions.R_wp_hodge_conjecture_R2, whereas the staged countable-chart file imports the quoted reductions path. Resolve the import against the pinned checker layout when activating these candidates; no import change is made here without a native check.
