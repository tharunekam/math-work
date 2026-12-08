# Exactly which fields and moduli admit rank nine on P(17)

For the fixed 0/1 off-diagonal adjacency of P(17), write ρ_m for the minimum rational rank of an integer matrix meeting every off-diagonal entry modulo m, with arbitrary independent diagonals.

**For every integer m≥2, ρ_m≤9 if and only if X²−X−4 has a root modulo m.** Equivalently, 17² does not divide m and every odd prime p≠17 dividing m belongs to the square residue classes 1,2,4,8,9,13,15,16 modulo 17. The exact value in this case is nine except at m=2,4, where it is eight. At every other modulus the rank is between ten and thirteen. It is thirteen at every multiple of three. The previous [ternary precision result and two-minor dyadic argument](https://github.com/tharunekam/math-work/pull/515) supply the rank-eight and dyadic cases, and the [integral witness](README.md) supplies the common upper bound thirteen.

Over every field K of characteristic other than two, a rank-nine fit exists exactly when X²−X−4 has a root in K. Every such fit is A+dI for a single root d. Thus over a field of characteristic different from two and seventeen there are precisely two rank-nine diagonals when the quadratic splits, and none otherwise. In characteristic seventeen there is exactly one, the constant 9. Rank eight is impossible outside characteristic two by the [earlier W16 unimodular minor argument](https://github.com/tharunekam/math-work/tree/13ff375d26709ba8ee92c6c9354f9c6a834b3829/research/lefttosolve/Erdos77.erdos_77/checkpoints/binary_local/induced-rank-edits).

## Three translated minors give the quadratic

Take T=(0,1,2). Select seven of the other fourteen vertices as I. Let J be the other seven. Use T followed by I as rows and T followed by J as columns of a 10×10 minor, in the listed order with I,J increasing. The diagonal coordinates x,y,z of T are its only unspecified entries. Its determinant P is a multilinear polynomial. For a subset S of T, the coefficient of the monomial indexed by S is the 0/1 determinant with all rows and columns of S deleted, because those coordinates occupy identical row and column positions. The executable checker evaluates every such coefficient by exact fraction-free elimination, and independently checks all eight Boolean substitutions on each full 10×10 matrix.

Encode I by the seven set bits of an integer mask on vertices 3,…,16, with vertex 3 at bit zero. Number the polynomial P by this mask. Three integer identities are enough away from two and seventeen:
$$P_{1485}(x,y,z)-P_{4887}(x,y,z)=68(z-x),$$
$$P_{2414}(x,x,x)=-4(x^2-x-4).$$
When a rank-at-most-nine integer fit exists modulo p^h, every such minor vanishes modulo p^h. At p distinct from two and seventeen, 68 is a unit. Translating the first identity gives d_{i+2}=d_i for all i in ℤ/17. Translation by two generates the group, so every diagonal is a single value d. The second identity forces d²−d−4=0. The argument works unchanged over any field where 68 is nonzero. The scalar elimination for the entire 17-periodic profile is included in [the Lean source](RamseyPaleyRankNine.lean).

## The ramified prime seventeen

For completeness, choose six additional masks 6554,7108,6826,4732,3163,6584. With x=9+u,y=9+v,z=9+w, their coefficient rows reduced over F₁₇ force
$$u-2v+w=0,\qquad uv=uw=vw=uvw=0.$$
This follows by ordinary Gaussian elimination on six rows with eight monomial coefficients. The four product identities leave at most one of u,v,w nonzero in any characteristic-seventeen field. The linear identity excludes that possibility as all three coefficients are units. Every rank-nine diagonal must therefore be constant 9 in characteristic seventeen.

Suppose a fit of rank at most nine exists modulo 17². Its reduction gives d_i=9+17u_i. For Δ=P₁₂₇₃−P₅₉₇₆, the value at (9,9,9) is 612 and the three first derivatives are (136,85,0), all divisible by seventeen. Thus Δ is congruent to 612 modulo 289 throughout this entire residue chart. Since 612 is congruent to 34 modulo 289, this is impossible. The companion Lean module proves the exact integer polynomial identity and the resulting divisibility obstruction on all triples. The [integer receipt](rank-nine-minors.json) records the actual masks, row and column sets, full coefficient vectors, and 17-row reductions. The [checker](verify_rank_nine.js) reproduces them.

## Attainment

The original W16 quadratic certificate gives an explicit 17×9 times 9×17 factorization of 8(A+dI) in ℤ[d]/(d²−d−4). It verifies both coefficients of each of 289 entries. In every field of odd or zero characteristic permitting the root, eight is invertible, giving an actual fit of rank at most nine. This includes the repeated root in characteristic seventeen. Over ℤ/p^h for odd p, an integral modular root gives a factorization with nine intermediates, hence at most nine nonzero local Smith generators. The symmetric integer lifting theorem gives an integer rank-at-most-nine fit. Equivalently, lift both modular factors to integer rectangular matrices and multiply, allowing a directed integer lift with unchanged residue. This establishes the required upper bound even when the modular root is multiple.

At two the quadratic has simple roots modulo two, and every dyadic precision admits rank at most nine by the earlier spectral lift. At every odd p≠17 the quadratic has a root iff 17 is a square modulo p, and such a root lifts uniquely along each branch because the derivative is a unit. At 17 it has the unique root 9 modulo 17 and no root modulo 289: an integer square congruent to 17 modulo 289 would be zero modulo 289. Quadratic reciprocity gives (17/p)=(p/17). Combining local rank-nine rectangular factorizations padded to the same width by CRT gives a single integer rank-nine candidate for every admitted composite. Conversely rank bounds descend to all prime-power divisors. This proves the classification.

These claims concern one true critical graph. They do not assert the limiting exponential growth rate of the diagonal Ramsey numbers.
