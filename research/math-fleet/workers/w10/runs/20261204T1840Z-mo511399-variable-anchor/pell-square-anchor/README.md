# Directed lifts of the three-mark models

The two original fibers have square anchors. At X=48 for (1,11,50) the three square roots are 7,23,49. At X=40 for (3,38,245) they are 11,39,99. This packet explores exact deformations of these two positive examples.

## A finite completion of two fixed square factors

Fix U²=1+aX and V²=1+bX for a positive integer X and positive distinct coefficients. Seek a third square W²=1+cX and a second positive integer input y obtained from the signed mixed translation by R+T_c. From the signed quadratic (1+c x)(1+v x) incident at X, normalize W>0, Q=±UV and v=(Q−W)/(WX). For a valid second input c≥a+b, v and Q−W are nonzero. Vieta gives
    y (W²−1)(W−Q)²=X[W⁴−(3+X(a+b))W²+2QW].
Reducing modulo W−1 and W+1 gives W−1|X(U∓V)² and W+1|X(U±V)², respectively. Thus all c and y are covered by finite divisor enumeration. The six anchored pairs from the two seed curves yield exactly the two original mixed pairs. All four ordinates are recomputed as integer square roots. The designation of the varying coefficient as the mixed torsion branch is part of this result.

## The anchored family c=r²+1

Put X=r²−1, r≥2, a=1, c=r²+1, s²=1+bX with signed s and 1<b<c. The mixed relation at X simplifies to c(y+1)=t² with t=(r³−s)/(s−r). An integer y makes this rational t integral. Equivalently s=r+rX/(t+1), so every t comes from a signed divisor of rX. Conversely, direct substitution tests every candidate. The ten specified consecutive Pell fibers r²+1=2u², starting from r=7, yield just the original pair r=7, X=48, y=7.

For an unlimited r write c=h u², h squarefree. As c divides t², hu divides t. Since (s−r)t=r³−s and r³≡−r mod c, write s=hu k−r. The bound b<c gives |s|<r², and hu>r, so |k|≤u. The case k=0 gives b=1. The case k=−u is impossible by the bound on s. For k=u, s=c−r and X|s²−1 implies r+1|4, hence r=3; then t=5 and 10 does not divide 25. For all remaining cases 0<|k|<u. Reducing u²(s²−1) modulo X gives 4k(k−ru)≡0 mod X. If k>0, r−1 divides 4k(u−k)≤u². If k<0, r+1 divides 4|k|(u−|k|)≤u². Thus r≤u²+1. Every prime of u is 1 modulo 4, and gcd(ru,X)=1. For each root r of −1 modulo u² in the resulting range, all possible k arise by choosing residues 0 or ru at each prime power dividing X/gcd(4,X). Exact checking of squarepart, coefficient, partner and each ordinate completes the calculation.

For every u≤5000, with no independent upper cut on b, c, r or y, there are 1,584 residue roots, 1,378 exact squareparts and four k satisfying the congruence and coefficient conditions. The sole valid mixed partner is the seed. The independent per-r divisor method agrees on every r≤500. A second signed mixed partner on the same anchor is impossible for r≥2: the two signs would respectively imply every prime factor of c divides s+r and s−r, forcing c to be a power of two. For odd r, c=2 modulo 8; for even r, c>1 is odd.

## Independently replacing a coefficient with all three marks fixed

For each of the six original coefficients d, keep the three squareclasses k_i of 1+x_i d fixed. Search for every positive integer d′≤10^100 under 1+x_i d′=k_i u_i². For two marks x<y with classes k,l the equation is (y k U)²−(xykl)V²=yk(y−x). Put xykl=D c² with D squarefree and N=yk(y−x). For any verified positive unit E=e+f√D of norm one, multiply a solution A+B√D by a power of E until √(N/E)≤A+B√D≤√(NE). Every such representative has |B|≤sqrt[N(e−1)/(2D)]. Thus direct enumeration of the finite interval of signed B, followed by multiplication by E and exact congruence, recovers all positive solutions under the cap; minimality of E is unnecessary. Each of the six coefficient classes contains only its original coefficient in this range. This preserves individual squareclasses. Other simultaneous replacements could retain the row-product-square condition.

Run lift.py, stratum.py 5000 500, fixed-anchor.py and seed-coefficients.py respectively. No six-input model has been established.
