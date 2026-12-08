# Far-range certificates for Erickson's conjecture

The strongest result in this packet is the **476m bound**. For every m≥3 and c≥476m there is an exact c-coloring of the countably infinite complete graph avoiding m colors on every infinite induced clique. Its proof refines the scalar calculation below by grouping occupancies into sixteen residue classes and using the sharp parity-specific support budget. [Proof and verification for 476m](FAR-476.md) · [Complete native receipt](native-476.json)

## The scalar 482m estimate

For every integer m≥3 and every c≥482m, a countably infinite complete graph admits an exact c-edge-coloring for which no infinite induced clique has exactly m colors. This is a mathematical consequence of the earlier four-role construction and a finite exact calculation. The full result here has not been checked in Lean.

The fleet's existing all-total ranges cover 3≤m≤2750 and m≥490000. Between them the required support size S lies between 76 and 992 inclusive. This argument changes the oversampling and the obstruction budget on that finite interval. It uses the four-role construction of Stacey–Weidl and Ranđelović, and the fleet's balanced six-slot/seven-slot proof and two exact coefficient recurrences. The endpoint results and original coloring argument are at immutable revisions. [Lower range](https://github.com/tharunekam/math-work/blob/6018b299b2a5430d30125c41720b7768ea749d44/research/math-fleet/workers/w842/support/balanced-low-targets/BANDS.md) · [Upper range](https://github.com/tharunekam/math-work/blob/29cb3f46415697e03b309c581346d3655d213977/research/math-fleet/workers/w842/support/balanced-gap-bridge-20261208/README.md) · [Four-role construction and original estimates](https://github.com/tharunekam/math-work/blob/b53a3983bf8eca883b5639507a13f400762225f9/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/balanced-slots-512.md).

## Sampling and integer budget

Write T(k)=k(k−1)/2. Choose k least such that T(k)≥m and put S=k+1, r=⌈S/2⌉. The previously settled triangular-plus-one and triangular-plus-two families leave m≥T(S−2)+3. Define q₀ as the greatest integer satisfying T(4q₀−1)+2<482(T(S−2)+3). The calculation checks the strict inequality and the failure for q₀+1.

For any q≥q₀ put E=80 and M=6q+E. In each of the four independent roles choose a uniform permutation of a multiset on q labels in which E labels have seven slots and all others have six. Let C count conflicting position pairs and D count the r-position sets occupying at most S labels across the roles. We need at least 6q+3 surviving positions. Hence it suffices to show E[C+D]<E−2. Some sample then has at most E−3 obstructions, since C+D is an integer. Deleting one position per obstruction gives the required capacity.

The same-role collision probability for two distinct positions is (30q+12E)/(M(M−1)). A conflict is contained in the union of four two-role collision events. The roles are independent, so E[C]≤2(30q+12E)²/(M(M−1)). This upper bound decreases in q because it equals 2(5+7E/M)² M/(M−1).

For D, fix the number of occupied labels in each slot population and role, with total occupancy u≤S. The logarithmic derivative in q of each nonzero term in the restricted sum is at most u/(q−E−r)−3r/(q+E/6), using the falling products for the regular binomial factors and the three uniform-subset denominators. Since u≤2r, this is strictly negative if 3q>10E+9r. The verifier checks that condition and q>E+r at q₀. Any occupancy term feasible for q≥q₀ is already defined at q₀ since q₀−E>r. Thus the restricted sum is bounded by its value at q₀, before extending to the unrestricted weighted sum.

At q₀ use the rational weight y=P/Q=(96/100)·15625S/[102024(4q₀−S)]. Let F(X) be the product of (1+y((1+X)⁶−1)) to power q₀−E and (1+y((1+X)⁷−1)) to power E. All coefficients are nonnegative and 0<y<1. For D use y^(−S)([Xʳ]F(X))⁴/binom(M,r)³. With H=r!Qʳ[Xʳ]F(X), the dense-tuple contribution is at most H⁴/[r!(M)ᵣ³ Pˢ Q^(4r−S)]. The exact program adds the rational conflict bound, cross-multiplies and verifies strict inequality with E−2. Its two independent recurrences compute the identical H on all 917 rows. The least margin, rounded down to millionths, is 6.768825 at S=992.

## Finishing the coloring

The original construction chooses an attachment shift h∈{1,2} and the least n with T(n)≥c−h and the required parity. Since c≥482m>T(4q₀−1)+2, we have n≥4q₀ and q=⌊n/4⌋≥q₀. The required number of supports is (T(n)−(c−h))/2≤(3n−6)/2≤6q+3. The surviving positions therefore realize the required exact total. The inherited parity and dense-tuple exclusions give the avoidance of m at every induced order, and the tail construction gives the countably infinite graph. [Original coloring argument](https://github.com/tharunekam/math-work/blob/b53a3983bf8eca883b5639507a13f400762225f9/research/math-fleet/workers/w842/paired/affine-grid/direction-cycle/occupancy-800.md).

The command, Node version, full stdout and source digest are in native-receipt.json. A second execution separately recorded every (S,q₀, floor(10⁶·margin)) in rows.json. The native run's rowsSha256 is the SHA-256 of that compact JSON array without its final newline.
