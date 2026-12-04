# Mixed-signature regular-window coefficients in growing bounded-root-discriminant families

Status: ordinary deduction from the fixed-field orientation theorem and the earlier explicit residue-limit argument, not a Lean theorem. Write d=[F:Q], r for the number of real places becoming complex, and assume r>=1. All fields K/F are quadratic over totally real F. The exact fixed-field interpretation, where it exists, is for the limit under dilation of a fixed pair of full regular windows. For equal-volume admissible disjoint open Jordan windows the same lower coefficient bounds the liminf and survives deleting o(n) points.

Set E_mix=(2/pi)^r sqrt(D_K/D_F) C, with C=2^(1-t) sqrt(kappa_K E_in E_ram)/(sqrt(pi) kappa_F), as in the companion. Define E_form by the very same formula with exponent d in place of r without changing the field, residues, or Euler factors. Then
    log E_mix / d = log E_form / d + (1-r/d) log(pi/2).
Here E_form is just an auxiliary positive expression, not the coefficient of any asserted CM extension.

Apply Sections 2--5 of the earlier full-CM-coefficient argument (source commit 96d9966a9da883234d4ca631ab601edeabb9dc16) to E_form. Their numerical estimates require only that F be totally real, K/F be quadratic, the root discriminants remain bounded, the joint degree-normalized split/inert/finite-ramified prime counts have limits, and the two explicit generalized Brauer--Siegel residue identities (5)--(6) hold. Those are the assumptions here. In particular the finite-ideal splitting formula in (6) is unchanged for mixed real signatures, and the unconditional archimedean basic inequality used in (16) applies to F, not K. Along any such family with d going to infinity one obtains
    liminf log E_mix / d >= gamma/2 + 1/2 + log(4/sqrt(pi)) + liminf (1-r/d) log(pi/2).
The first three terms sum to 1.602537250645957.... This is an inequality on actual full-window leading lower coefficients because of the orientation realization. There is no uniform radius threshold in the field or windows. This does not bound general sparse subsets, moving congruence restrictions, or configurations outside their individual-field asymptotic regimes.

Primary sources: Tsfasman--Vladut, https://arxiv.org/pdf/math/0205129, Proposition 3.1 and Theorem 7.3, and Griffon--Lebacque--Remond, https://arxiv.org/pdf/2105.01023, Theorem A/D for their respective hypotheses. The application above assumes the two residue identities; it does not assert them unconditionally for arbitrary mixed-signature families.
