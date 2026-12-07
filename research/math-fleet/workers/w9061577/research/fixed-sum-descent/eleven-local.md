# Integral fixed-sum fibers in the original component-survivor set

The original 128-fiber table left eleven cases with nonempty component classes. The full-rank native two-descent outputs for these eleven are in `verification/eleven-positive-rank-fibers/` at `5e5d4a221e268a7ba6820c73e855ab9e1a919e4b`. This replay rules out every nonneutral Selmer class on seven of those fibers and one class of the rank-two fiber j=9. The universal nonhalving criterion in `Universal.lean` already rules out the neutral class. These are fixed signed pair sums j = (x+y)/2 on the odd-coordinate model for 8782.

For a primitive quartic representative y²=F(s,t), the audited Hessian covariant gives the elliptic abscissa X = G(s,t)/(B F(s,t)). The verifier checks the normalized covariant against its algebraic Kummer identities. In a sought solution X=−6jz and 6j d² = 210768−2j³+2j−z³+z, with z odd and j+d odd. Divide the five G coefficients and 6jB by their common divisor, then reduce both equations modulo q. At p-adic primitive pairs one may scale the unit denominator coordinate to 1. Scaling multiplies both quartics by a unit fourth power, preserving their ratio and preserving the property that F is a square. The two nonoverlapping charts are therefore (u,1) for every u modulo q and (1,pu) for every multiple of p modulo q. The verifier admits every possible z of the requisite parity and every d residue of the requisite parity. An empty residue set rules out an integral solution throughout that particular Selmer class.

The composed classes for j=9 and j=57 have large original coefficients. The input supplies rational changes of variables as an explicit list of shifts, rescalings and reversals. For each total substitution M, the replay checks det(M) ≠ 0, existence of a nonzero square factor S², and both homogeneous identities F₀(Mv)=S²F(v) and G₀(Mv)B=S²G(v)B₀. Five distinct univariate evaluations suffice for each degree-four identity. M is invertible over the rationals, so permits all rational projective inputs; normalizing the new input to primitive integers retains representability of F as a rational square, hence as an integer square.

| j | Nonneutral classes excluded | Sufficient modulus by class |
|---|---:|---|
| −58 | 1/1 | 8 |
| −32 | 1/1 | 8 |
| −12 | 1/1 | 4 |
| 3 | 1/1 | 5 |
| 9 | 1/3 | F2 at 8 |
| 12 | 1/1 | 32 |
| 27 | 1/1 | 4 |
| 57 | 3/3 | 4, 8, 4 |

Run `node research/fixed-sum-descent/eleven-local.mjs` from the worker directory. Its JSON output must equal `eleven-local.receipt.json`. The ledger through |j|≤64 now has 124 excluded nonzero fibers and four open fibers: −19, −16, −2, 9. This aggregate uses the exact arithmetic and descent results documented for the earlier 117 as well as these finite local computations. The whole 8782 existential remains unresolved.
