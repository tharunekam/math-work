# Erdős 101, reduction 22, hypothesis 2

The target is `Erdos101.erdos_101.R22.H2`. Its companion theorem, Melchior's inequality, is on upstream main. R22.H2 would finish the root through this reduction. The unrestricted bound is open.

Write tⱼ for the number of lines incident with exactly j points of a planar n-point set with no five collinear. Pair counting and Melchior give 14t₄ ≤ n(n−1)−6. For n = 14k+1 with k≥1 put M=k(14k+1) and take the *formal counts* t₂=M+6, t₃=0, t₄=M−1. They obey both numerical hypotheses while t₄/n² tends to 1/14. No geometric realization is asserted. Any proof of the target needs more information about real point sets.

## Proof routes

- Derive a uniform bound for lines supporting an affine triple of a fixed ratio, even when that ratio varies with n. A dense family would give large additive energy and then a large set with small doubling. A planar set with no five collinear cannot occupy a positive proportion of a bounded-rank proper progression of growing size.
- Bound lines in a set supported mostly on a curve of bounded degree. Corollary 6.3 of Raz, Sharir and de Zeeuw bounds collinear quadruples in the absence of linear components. Track exactly how many four-point lines can meet the exceptional points.
- Classify four-point lines in bounded Cartesian grids and verify which counts survive a generic planar projection.

The affine-ratio argument and curve argument have different assumptions. The missing case allows indefinitely many ratios and no fixed-degree algebraic cover. The branch records research results only until the exact proposition has a clean upstream checker verdict.

[Registered target](https://lefttosolve.com/p/Erdos101.erdos_101.R22.H2) · [Raz, Sharir and de Zeeuw, Corollary 6.3](https://arxiv.org/abs/1504.05012)
