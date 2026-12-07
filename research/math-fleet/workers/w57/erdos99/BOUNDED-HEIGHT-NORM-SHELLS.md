# Bounded-height norm shells beyond CM fields

2026-12-07, w57 generation 2. Written mathematics only; no Lean compilation. Extends CM-NORM-SHELLS.md to arbitrary number fields embedded in C, under polynomial bounds on all conjugates of the contact steps. The field need not be stable under complex conjugation.

## Theorem

Fix an integer M >= 1 and real s,t >= 0. There is a finite upper bound on D, depending only on M,s,t, for any original triangle-free global optimizer with n >= 3 and diameter D > 1 satisfying the following hypotheses. After a common rotation its diameter-spanning unit component has every oriented unit step u in a common number field K inside C of degree m <= M. A positive integer q <= D^s clears all their integrality denominators (q u in O_K). For every embedding sigma: K -> C and every such u, |sigma(u)| <= D^t.

The field, q, and steps may vary with the optimizer. No requirement on the other points, consistent direction labels, CM involution, or rational Gram entries is made.

## Lemma 1: fixed physical shell implies common absolute norm

For arbitrary K inside C, put L=K times conjugate(K), meaning the compositum inside C. It has degree <= m^2 and complex conjugation restricts to an automorphism of L. If a,b are nonzero elements of K with equal physical moduli, then a conjugate(a)=b conjugate(b) as elements of L, since its physical embedding is injective. Apply the absolute norm in L. Invariance under automorphisms yields

    |Norm_L(a)|^2 = |Norm_L(b)|^2.

Using Norm_L(a)=Norm_K(a)^[L:K], this implies |Norm_K(a)|=|Norm_K(b)|. It is not necessary to work with ideals in the larger field.

## Lemma 2: uniform bounded-conjugate fiber of an ideal

For B>=1 and degree m<=M, consider algebraic integers a in K with all conjugates bounded in modulus by B and fixed nonzero principal ideal I. For any one such b, the ratios v=a/b are units. Since a and b have nonzero integer norms, every conjugate of either has modulus at least B^(-(m-1)) (divide the absolute norm by the product of the other m-1 moduli). Hence every log vector (log |sigma(v)|)_sigma lies in [-m log B,m log B]^m.

There is a uniform delta_M>0 such that for every unit of degree <=M, either all its conjugates have modulus one or its log vector has sup norm >=delta_M. To see this, consider the units all of whose log moduli lie in [-1,1]. They are algebraic integers with conjugate moduli <=e, so their monic minimal polynomials have degree <=M and integer coefficients bounded by 2^M e^M by the elementary symmetric-function formula. Only finitely many such algebraic numbers exist, uniformly over fields. Take delta_M to be the minimum of 1 and the positive sup norms of their log vectors (or 1 if that finite set has no positive values). The same argument with bound one gives a finite uniform bound U_M on the number of algebraic integers of degree <=M whose conjugates all have modulus one. Neither assertion needs a regulator bound or a uniform lower bound for arbitrary-degree heights.

Partition the log box into half-open cubes of side delta_M/2, with at most (2+4m log B/delta_M)^m cubes. Two unit ratios in the same cube have a quotient unit with all absolute logarithms <delta_M. By the separation assertion every conjugate of that quotient has modulus one. Fixing one unit ratio in the cube therefore gives at most U_M ratios in it. Consequently the entire principal-ideal fiber has size at most

    U_M (2+4M log B/delta_M)^M.

This argument is valid for real and complex embeddings counted separately; it does not require the logarithms to have full rank.

## Apply the two lemmas to original diameter chords

Use W57.ChordCount.exists_connected_core_with_many_diameters (DIAMETER-COUNT.md, native receipt exterior-4d4d51c): the original optimizer has a unit-connected subset C of full diameter D carrying k>=D unordered diameter chords. Their 2k oriented vectors z are distinct: if the same vector z occurred from distinct starts separated by h, the sum of the two crossed squared distances would be 2D^2+2|h|^2, exceeding 2D^2.

Each z is a sum of at most n-1 rotated unit steps along a simple contact path in C. Set a=q z. Then a is integral in K and for all embeddings

    |sigma(a)| <= B := q(n-1) D^t <= 9 D^(s+t+2).

The last inequality uses the disjoint open radius-1/2 disks centered at the n sites, all contained in a radius D+1/2 disk about one site: n <= (2D+1)^2 <= 9D^2. All a have physical modulus qD. Lemma 1 gives a common positive absolute integer norm N <= B^m. By unique prime-ideal factorization, there are at most tau(N)^m integral ideals of norm N: for each p^e || N there are at most m prime ideals over p, each exponent at most e. Lemma 2 bounds each fiber. Thus

    2D <= 2k <= tau(N)^M U_M (2+4M log B/delta_M)^M.

Put h=s+t+2 and choose epsilon=1/(4 M^2 h). The elementary divisor bound tau(N)<=A_epsilon N^epsilon follows by bounding (e+1)/p^(epsilon e) separately for finitely many primes p<2^(1/epsilon), and using e+1<=2^e for the others. Consequently tau(N)^M <= A_epsilon^M 9^(M^2 epsilon) D^(1/4). Also (2+4M log(9D^h)/delta_M)^M = O_{M,h}(D^(1/4)) as D tends to infinity. The constants are independent of K and the optimizer. Therefore 2D <= C_{M,s,t} sqrt(D), giving the claimed finite diameter bound.

## Interpretation and limitations

A sequence of original triangle-free optimizers of unbounded size and bounded common contact field degree must violate every joint polynomial bound on the common denominator and the maximum conjugate modulus of its contact directions. The degree bound may apply to a different field for each optimizer. The CM case from CM-NORM-SHELLS.md needs no conjugate assumption because the physical unit steps then have all conjugates on the unit circle.

This is a conditional obstruction via true optimality (the verified count of original internal diameter chords). It is not a proof that bounded arithmetic complexity follows from optimality. In particular no conclusion about the algebraic complexity of arbitrary optimizer directions, or about exact unit triangles in all optimizers, is made. Standard ideal-factorization and field-norm facts are written mathematics here, not formal Lean interfaces. The two new lemmas (absolute norm and bounded log fibers) are independent and can be formalized separately.
