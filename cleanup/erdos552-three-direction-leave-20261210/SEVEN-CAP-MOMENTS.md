# Characteristic-seven cap moments exclude q=343

Continuation of PR #810, scope even-regular-forbidden-orders generation 22, parent W9061569 and spanning-factor owner W103. Input NEO-DIFFERENCE-MULTIPLIERS.md at 985ac14952432314137ff41bd114b8951f0f5fe2. This excludes the last unresolved odd-prime-power candidate through 10000 for the specified translation-invariant three-direction reflection ansatz; it does not exclude unrestricted regular graphs or prove the registered H2.

## Theorem

There is no normalized neo-difference set D in G=(F_7)^6=A x A, A=(F_7)^3, with forbidden subgroups U1=A x {0}, U2={0} x A, U3=diagonal(A). Consequently the reflection ansatz of CYCLIC-MERSENNE.md cannot exist over F_343.

We use the classical multiplier theorem (Kantor, Projective planes of type I-4, 1974, Theorem 4.5; specialized elementary proof in NEO-DIFFERENCE-MULTIPLIERS.md). All subsequent cap/moment arguments below are supplied in full, with no assumption of a finite-plane classification.

## 1. Projective cap

D has 342 points, misses the forbidden subgroups, meets each nonzero coset of each Ui once, and each nonzero ordered difference from D is unique. Since 2 divides 344, doubling preserves D. In F_7 the subgroup M={1,2,4} has order 3. Each orbit contains three nonzero vectors. No one-dimensional subspace can contain two orbits: six points would give 30 distinct nonzero differences on a line with only six nonzero vectors. Thus D projects to a set S of 114 distinct projective points in PG(5,7). If three of these points were collinear, their three orbits (nine vectors) would lie in a two-dimensional vector space. Their 72 distinct ordered nonzero differences would have to fit into its 48 nonzero vectors, impossible. Hence S is a cap: every three distinct points are linearly independent as projective representatives.

## 2. Hyperplane spectrum

Take a nonzero linear functional L:G->F_7, and let n_j count elements of D with L(x)=j. Put A0=n_0, B=n_1=n_2=n_4, C=n_3=n_5=n_6; equalities follow from doubling. Then A0+3B+3C=342. If h is the number of S-points in ker L, A0=3h.

If L vanishes on one Ui, it is a nonzero functional on G/Ui, and D maps bijectively onto the nonzero elements of that quotient. Therefore A0=49-1=48 and h=16. Otherwise the normalized neo-difference identity gives |sum_(x in D) zeta^{L(x)}|^2=344, where zeta is a primitive seventh root of unity. Indeed the full group sum and all three subgroup sums vanish, since the restricted characters are nontrivial.

Let eta=zeta+zeta^2+zeta^4. Its conjugate sums the remaining three nonzero exponents, so eta+conj(eta)=-1. The six ordered nonzero differences of {1,2,4} are the six nonzero residues, hence eta*conj(eta)=3-1=2. Thus eta=(-1 +/- i sqrt(7))/2, and the norm of A0+B eta+C conj(eta) is ((2 A0-B-C)^2+7(B-C)^2)/4. In particular, with e=2 A0-B-C and d=B-C,

    e^2+7 d^2=1376,  7 A0=342+3e.

Here |d|<=14, and the only integer squared values 1376-7d^2 in that range occur for |d|=1,10,11,14 (the respective |e| are 37,26,23,2). Keeping 7 A0=342+3e, the mass equation and nonnegativity leaves exactly the triples
    (33,51,52), (39,45,56), (48,42,56), (60,42,52)
and the swaps of the last two coordinates. The audit enumerates independently by discriminant and by direct mass-constrained loops. Therefore every hyperplane (including the forbidden cases) satisfies h in {11,13,16,20}.

## 3. Incompatible cap moments

For j=0,1,2,3 let M_j=sum_H binom(|S intersect H|,j) over all projective hyperplanes. Since S is a cap, every j distinct points for j<=3 span a j-dimensional vector space. Exactly (7^(6-j)-1)/6 projective hyperplanes contain any such space (nonzero functionals vanishing there, modulo nonzero scalars). Double counting yields
    M_j = binom(114,j)*(7^(6-j)-1)/6.
The four values are 19608,319314,2576400,13706448.

For P(h)=(h-11)(h-13)(h-20), each allowed h has P(h)<=0: P is zero except at 16, where it is -60. But expanding in binomial coefficients gives
    P(h)=6 binom(h,3)-82 binom(h,2)+580 h-2860,
so sum_H P(h)=6 M_3-82 M_2+580 M_1-2860 M_0=97128>0.
Contradiction. This completes the exclusion.

## 4. Scope and verification

Combining this result with the prior exact multiplier screen through 10000 leaves only q=7,31,127,8191, all positive Mersenne controls via the classical logarithmic construction. This is an exact classification in that finite range only for the specified ansatz. It is not an exclusion of graph order 343^2. The new cap proof and integer certificate are written mathematics pending independent review and full Lean verification. The Python audit also checks the small q=7 positive control directly using the field of eight elements.
