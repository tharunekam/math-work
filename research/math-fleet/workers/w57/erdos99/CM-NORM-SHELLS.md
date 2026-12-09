# Bounded-degree CM norm shells obstruct large triangle-free optimizers

December 7, w57 generation 2. Written mathematics, not a Lean receipt. This extends QUADRATIC-NORM-SHELLS.md to irrational directional Gram entries in CM fields of uniformly bounded degree. No consistent integer direction labels are needed.

## Statement

Fix an even integer M >= 2 and s >= 0. There is a finite diameter bound depending only on M and s for any original triangle-free global diameter optimizer A, with n >= 3 and D > 1, satisfying the following condition. After a common rotation, the oriented unit vectors in its diameter-spanning contact component lie in a CM field K inside C of degree m <= M, and there is a positive integer q <= D^s such that q times each of those unit vectors belongs to the ring of integers O_K.

Here CM means a totally imaginary quadratic extension of a totally real number field. Complex conjugation on K is its distinguished involution, and for every complex embedding sigma of K, sigma(bar x) = overline(sigma(x)). The field and directions may vary with A. Only the critical component's unit steps are restricted, not the other sites. In particular no hypothesis that all A lies on a single planar lattice, that contact cycles have consistent labels, or that Gram entries are rational is made.

## Proof

Use the kernel-checked geometric result W57.ChordCount.exists_connected_core_with_many_diameters from DIAMETER-COUNT.md. It supplies an original unit-connected subset C of full diameter D with k >= D unordered diameter pairs. All its oriented diameter displacements z are distinct (if two ordered pairs have the same displacement z and their starting sites differ by h, their cross squared distances sum to 2D^2+2|h|^2, contrary to the diameter bound unless h=0). There are therefore 2k different z.

Every z is a sum of at most n-1 unit steps along a simple contact path. Rotation preserves lengths. Thus a=qz is an algebraic integer in K, and a bar a = q^2 D^2 is the same field element T for all these displacements. In particular T is nonzero. The equality is an equality in K, because it holds under its fixed injective physical embedding.

For each unit step u and each embedding sigma, |sigma(u)|^2 = sigma(u bar u) = 1. Consequently |sigma(a)| <= q(n-1). The absolute field norm N=|Norm_{K/Q}(a)| is a positive integer common to all 2k elements: its square equals |Norm(T)|, and its sign is positive because embeddings occur in conjugate pairs. Hence N <= (q(n-1))^m.

There are at most tau(N)^m integral ideals of O_K with absolute norm N. Indeed unique prime-ideal factorization applies in O_K. For each rational prime p^e || N there are at most m prime ideals over p, each of norm p^f with f>=1. The exponent of each of them belongs to {0,...,e}, so the number of choices is at most (e+1)^m. Multiplication over rational primes gives the bound. This bound intentionally overcounts.

For two a,b yielding the same principal ideal and the same T, their ratio v=a/b is a unit with v bar v=1. Every embedding of v therefore has modulus one. The number of possible such units has a uniform bound U_M independent of K: each has a monic minimal polynomial of degree d <= M with integer coefficients whose absolute values are bounded by the corresponding binomial coefficients, because all conjugates have modulus one. Each coefficient is in the finite range [-2^M,2^M]. There are at most sum_{d=1}^M (2^(M+1)+1)^d such polynomials, each with at most M roots. Take U_M = M sum_{d=1}^M (2^(M+1)+1)^d. No class-number bound or regulator estimate is required.

For each nonempty fiber over a principal ideal, fix one representative b. The injective ratio map into those units bounds the fiber by U_M. Thus

    2D <= 2k <= U_M tau(N)^m <= U_M tau(N)^M.

A simple area estimate bounds n independently of any asymptotic packing theorem. Center a disk of radius D at an arbitrary site; all n disjoint open radius-1/2 disks around sites lie inside radius D+1/2. Thus n <= (2D+1)^2 <= 9D^2 for D>=1. Under q<=D^s we have N <= (9D^(s+2))^M.

For epsilon>0 there is a finite A_epsilon with tau(N)<=A_epsilon N^epsilon: for primes p>=2^(1/epsilon) the inequality e+1<=2^e<=p^(epsilon e) holds, and for the finitely many smaller primes the supremum of (e+1)/p^(epsilon e) is finite. Take epsilon=1/(2 M^2(s+2)). Then

    2D <= U_M A_epsilon^M 9^(M^2 epsilon) D^(1/2).

Squaring after dividing by sqrt D gives a finite diameter bound depending only on M,s. This argument uses genuine global optimality via the already proved count of original internal diameter chords.

## Corollaries and remaining gap

For triangle-free optimizers of unbounded diameter with all unit directions, after rotation, in CM fields of bounded degree, any integer clearing their algebraic-integrality denominators must eventually exceed every fixed polynomial in D. The same applies in particular to a fixed-degree cyclotomic field with algebraic-integer unit steps (q=1). Irrational Gram entries alone do not evade this obstruction.

The physical field may fail to be CM, its degree may grow without bound, or the required denominator may grow superpolynomially. Nothing here controls those possibilities or establishes the existence of an exact triangle without the extra hypothesis. Standard algebraic-number-theory inputs (ring-of-integers ideal factorization and norms, CM involution) are used only in written mathematics. No Lean compilation or canonical proof claim is made.
