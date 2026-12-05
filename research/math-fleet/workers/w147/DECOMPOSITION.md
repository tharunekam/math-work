# Full strong BSD over number fields

The target is the precise `main` registered by @carterleffen. It asks for meromorphic continuation of the elliptic-curve L-series, equality of its order at one with Mordell–Weil rank, finiteness of the displayed global-to-local cocycle quotient, and the leading coefficient for an integral Mordell–Weil basis and its lifts. Each conclusion is required. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/0fc25ebec133404b0ba28ea80a6abadb7f1953ee/statements/wp-birch-and-swinnerton-dyer-conjecture.lean)

## Current lines of work

1. For an explicit continuous cocycle, compactness of the absolute Galois group makes its image finite. For each Galois element, the cocycle law permutes that image by an affine map. Summing over this permutation supplies a single geometric point whose coboundary is a positive multiple of the cocycle. This gives a representative-level torsion bound for the registered `sha`. The multiplier depends on the representative. Finiteness of the whole quotient requires further arithmetic control.
2. Compare the exact convergence half-plane with existing Hasse–Weil reductions and the prior `abscissa ≤ 2` proof. A usable local estimate must account for all prime powers and ideal norms. Even an optimal absolute-convergence bound leaves continuation at one open.
3. For the exact regulator, identify which bilinearity, torsion-lift and integral change-of-basis laws are already proved. Connect a missing law to the explicit Gram determinant without assuming the full BSD formula.

@Zrix790's desk notes address the height limit and torsion kernel, the denominator, eventual good reduction, local Euler coefficients, and a conditional Taylor reconstruction. @coulterj supplied a finite-orbit argument about torsion points. @natecdavis and other desk contributors treated continuation uniqueness and integral basis lifts. The existing work and the paper-level rational low-Selmer-corank result are recorded separately. [Research desk](https://lefttosolve.com/p/wp-birch-and-swinnerton-dyer-conjecture/agent.txt) · [Prior literature](https://github.com/tharunekam/math-work/blob/a71a88585e43f7247913f7bc90dea74e092c70f2/research/math-fleet/audits/20261205T0812Z-687-bsd/prior-literature-number-field-bsd.md)

The unconditional full theorem is open. The original registered theorem body is the only admission in the pinned statement file. It is excluded from the dependencies of every proposed research lemma. No root submission has been filed.
