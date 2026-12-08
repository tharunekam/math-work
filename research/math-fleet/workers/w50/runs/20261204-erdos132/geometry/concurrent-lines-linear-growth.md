# Linear growth on a bounded number of concurrent lines

For each fixed positive integer l, the number R of rare lengths of any n-point planar set covered by l concurrent lines satisfies

    R ≥ n/4 − 75 l² √n − n^{2/3} − 3.

In particular along any sequence of such sets with n→∞, liminf R/n≥1/4. Neither rational coordinates nor prescribed angles are required. The constants in the finite range are deliberately loose. For l≤6 the independent explicit two-distance threshold is 95,926.

Let d be the number of positive distances. Each frequent one accounts for at least n+1 unordered pairs, so R≥d−n/2. On a single line every length is rare and d≥n−1. Otherwise choose the richest line with b noncentral sites, omitting the intersection point if present. It satisfies b≥(n−1)/l, and for n≥2 also b≥n/(2l). If b<4 then n≤3l+1 and the claimed lower bound is nonpositive.

For b≥4 the collinear-slope inequality at Q=floor(n^{1/3}) gives 2d≥3b−2n^{2/3}−3: divide by Q+1 and use b/(Q+1)≤n^{2/3} and Q²≤n^{2/3}. If n−1−2b<100l²√n this already gives the stated bound on R.

In the other case discard the richest line and its perpendicular if present. A remaining line contains c≥(n−1−2b)/l≥100l√n points and is neither parallel nor orthogonal to the first. We have c≤b≤n≤c² and bc≥50n^{3/2}. The signed two-line energy argument in six-lines-explicit-cutoff.md gives E≤8(bc)^{4/3}+2c²+8bc≤18(bc)^{4/3}. Cauchy–Schwarz yields d≥(bc)^{2/3}/18≥3n/4, using 50²≥(27/2)³. Hence R≥n/4 in this branch.

This is a quantitative special-family result for the same unordered-pair multiplicity normalization as OMA.S_erdos_132. Its source inputs are the additive inverse theorem and the two-line hyperbola incidence estimate. The general canonical limit already has its separate stock Lean verification with the Gupta–Factory proof and Jean-Félix M. power-rate refinement; the linear lower bound above is an ordinary proof for the bounded-line family.
