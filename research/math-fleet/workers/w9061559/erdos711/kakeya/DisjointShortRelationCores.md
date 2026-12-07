# Disjoint short-relation cores and direction-only elimination

Written theorem and executed finite audit. This strengthens ShortRelationCore.md by obtaining redundant, start-free relations. It is not a Lean verdict, stock acceptance or a solution to the open modular expansion child.

Let D have m distinct directions in [1,n], each with a chosen k-term progression of distinct points, in Z or Z/qZ. Write s for the cardinality of their union. Assume 3<=a<=k and a(a-1)^(t-1)>m. Put C=floor(s/(k-a+1)), which is positive for a nonempty family.

**Theorem.** For every integer L>=0 there exist pairwise disjoint B_1,...,B_L subset D, each of size at most C, such that each survivor d in R=D minus their union has, for each l, a relation

    h_(l,d) d + sum_(e in B_l) h_(l,e) e = 0

in the ambient group, with nonzero pivot h_(l,d), at least one nonzero core coefficient, at most 2t nonzero coefficients total, and coefficient magnitudes at most k-1. Thus |R|>=m-LC. If q>2t(k-1)n, each relation lifts to an integer equality.

Proof: Apply the maximal short-cycle-free core construction of ShortRelationCore.md successively to the rows remaining after previous cores have been removed. The bound on the number of rows and union sites never increases, so the same a,t,C work each time. Every final survivor was rejected from each core; its short cycle uses only that row and rows of that core. Each cycle yields the stated relation by telescoping the site coordinates. Empty remaining families are harmless. The lifting bound is the same as in the original single-core theorem.

**Eliminating the pivot direction.** For fixed survivor d and L>=2, multiply relation l by h_(1,d) and subtract relation 1 times h_(l,d), for l=2,...,L. The resulting L-1 relations involve only B_1 union B_l, have at most 4t-2 nonzero coefficients of magnitude at most (k-1)^2, and are linearly independent over Q: each has a nonzero coefficient in its own B_l, and every other such relation vanishes there. The original L relations for fixed d are likewise independent over Q. The elimination holds as an integer equality if the original relations lift, with no larger modulus needed. No assertion of independence across different survivors is made. If all directions are distinct primes greater than k-1 and the original relations lift, each has support at least 3: a two-term integer equality would force one of those primes to divide a nonzero coefficient of magnitude at most k-1.

**Robustness.** Each surviving direction is reconstructed from any one intact core using its fixed relation coefficients, over Q in the integer case; in a prime field this also works if q>=k. Any deletion of at most L-1 core rows leaves at least one intact core. These relations do not involve starts, unlike the elementary two-position reconstruction formula.

**Power budget.** For a putative violation m>b*s, choose L=floor(m/(2C)); at least half the directions survive and L>=floor(b(k-a+1)/2). For k=ceil(n^alpha), b=ceil(n^beta), a=max(3,ceil(sqrt(k))), t=ceil(2/alpha)+3, the hypothesis holds eventually, and L is Omega(n^(alpha+beta)). When alpha+beta<1/j, the budget (nkb+1)^j<=n^(j+1) holds eventually. The integer formulation in FiniteModulus.md permits any sufficiently large modulus, and q>2t(k-1)n ensures lifting. Therefore a counterexample requires polynomially many disjoint short-relation cores simultaneously generating at least half its directions, and for every survivor polynomially many independent core-only relations. This does not give an upper bound on the number of possible cores or exclude densely structured direction sets. In particular it is not a proof of the required expansion.

The deterministic replay check_disjoint_relation_cores.js constructs actual shortest-path witnesses in the incidence graph, checks the core sizes, survivor count, coefficient bounds, modular equations, integer lifts and pivot eliminations. It is a finite sanity check, not the general proof. The audit's integer and modular cases include nondeficient families; the counts for prime-only lifted cases must be read literally, not inferred from the theorem.
