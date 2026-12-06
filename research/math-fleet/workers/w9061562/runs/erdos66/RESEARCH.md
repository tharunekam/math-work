# Erdős 66: finite-state constructions and the remaining rounding problem

The target is the ordered representation count in FormalConjectures at 9097e2f90e66d2f6244209cb1c07f7120d17ec53. Canonical R1.H1 treats the fractional density. The unproved R1.H2 asks for indicators with bounded prefix discrepancy and small centered quadratic convolution. Upstream batch 192812 separately proposes a high-moment reduction. Neither supplies the needed indicators.

## Finite-state obstruction

Write B(N) for the number of elements of A in [0,N], and T(N) for the sum of the ordered representation counts through N. Counting ordered pairs gives
`T(N) ≤ B(N)^2 ≤ T(2N)`.
Consequently even two-sided bounds r_A(n) comparable to log n force B(N) comparable to sqrt(N log N).

Suppose membership in A were recognized by a finite automaton reading base-b digits for some fixed integer b ≥ 2. Allow leading zeroes (a finite-state modification). The count of accepted words of length 2m counts numbers in [0,b^(2m)) and has the form u M^(2m) v. Thus its quotient by b^m is a linearly recurrent real sequence. The prefix bounds force this sequence to grow on the order of sqrt(m).

No linearly recurrent real sequence z_m can satisfy both z_m → +∞ and z_m/m → 0. To see this, factor an annihilating polynomial as (X-1)^d P(X), where P(1) ≠ 0, and let E denote the forward shift. Then P(E)z is a polynomial sequence, since its d-th finite difference vanishes. Each fixed shift of z is o(m), so the polynomial is o(m), hence constant. Summing P(E)z from 0 to n−1 and dividing by n gives P(1) times the Cesàro average of z, with an error tending to zero: shifting a partial sum by a fixed j changes only its first and last j terms, each end contribution being o(n). This contradicts divergence of the average. The argument includes d=0.

This rules out every fixed-base automatic membership rule, including arbitrary digit automata with carries represented in the state. It makes no restriction on more general sets. Kernel verification will be recorded separately and only for the exact statements compiled.

## Independent work

* Verify the pair-count sandwich and the recurrence obstruction with the pinned Lean toolchain.
* Test a different class of constructions based on unions of digit blocks via their sumsets.
* Analyze the signed generating function and its consequences for residue bias.
* Investigate dependent rounding beyond the finite-state class. The full theorem stays open.
