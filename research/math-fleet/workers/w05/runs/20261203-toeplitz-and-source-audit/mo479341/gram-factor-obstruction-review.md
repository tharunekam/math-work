# Independent review of the Schur Gram obstruction

The controller reviewed `gram-factor-obstruction.md` at SHA-256
`b2bd239ca66e070bbc56c822a43798101dcb1bb95df6847ae876636eb674608c`.
This is a mathematical review, not a Lean or official-checker result.

## Findings

The displayed two-by-two determinant identity is exact. Each factor is linear
in `p_10` with constant nonzero leading coefficient, so it is irreducible in
the polynomial ring over the rationals. This use of linearity would not be
valid for an arbitrary nonconstant leading coefficient; the note supplies
the required constant `1/10` explicitly.

The decisive Littlewood–Richardson coefficient calculation is valid. In
three variables, subtracting the rectangular partition `(2,2,2)` from
`(4,4,2)` reduces the three relevant products to the coefficient of `s_22`
in `s_2^2`, `s_11^2`, and `s_2 s_11`, respectively. Their coefficients are
`1,1,0`. Specialization preserves these coefficients because the retained
Schur polynomials with at most three rows are linearly independent. At the
exceptional shape the matrix coefficient is therefore the identity, while
the minus factor has coefficient `-1`. The positive coefficient at `(9,1)`
precludes repairing its sign by multiplication by a negative scalar.

The other matrix coefficients are positive semidefinite by the stated
eigenvalue estimate. The two exhibited coefficient matrices cannot have a
common invariant line. The scalar highest-power-sum coefficient also rules
out a constant congruence decomposition into two one-dimensional pencils.
The Fourier compression argument respects the required rank bounds: the
one-dimensional trivial and sign representations contribute zero, and all
other coefficient matrices have rank at most two. Normalization changes the
determinant by a positive rational scalar, preserving the mixed signs.

The scope limitation is essential and is correctly stated. The example is a
compression by arbitrary constant vectors, not the designated noncrossing
coordinate subset. Its minus factor vanishes at `p_i = -2`, while the
classical order-ten determinant does not. It is not a counterexample to
MO479341. It rules out the proposed inference from the listed weaker matrix
properties.

The new restrictions on genuine factors are consistent. The conjugation
involution acts by diagonal sign conjugation on the actual matching matrix.
For a weighted-homogeneous factor of weight `n*d`, the least ordinary
monomial degree is `d`, uniquely attained by `p_n^d`. Its coefficient is
nonzero. The coefficient of `p_1^(n*d)` is also nonzero: specializing every
other power sum to zero makes the full matching matrix diagonal and its
determinant the single monomial `p_1^(n*C_n)`; hence no factor can vanish
under this specialization. These observations justify the stated degree
and valuation after setting all power sums equal.

The classical input was independently checked against Di Francesco,
Golinelli and Guitter, *Meanders and the Temperley–Lieb algebra*,
https://arxiv.org/pdf/hep-th/9602025, equations (5.10)–(5.15): the root
locations and the nonsingularity of the one-component incidence matrix are
explicit there. Some exponents in the product representation can be
negative; cancellation does not change the conclusion that every remaining
root lies strictly between `-2` and `2`.

## Verdict

The note is suitable as a scoped research checkpoint. It contains a complete
counterexample to a proposed proof method and additional necessary
conditions on genuine factors. The full meander conjecture remains open,
and no new canonical proof submission or acceptance follows from this review.
