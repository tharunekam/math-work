# Separating distance sets in Erdős 1082(i)

Research note for JSP-000899, 4 December 2026. The global question for arbitrary finite subsets of the real plane remains open. The results below give sufficient conditions and necessary conditions on a smallest counterexample. I have not established priority for these statements or checked them in Lean.

## A majority subset with separated lengths

Let a finite planar set P have no three collinear points. Write P as a disjoint union of nonempty A and B of sizes a and b. Let k be the number of positive squared distances within A, and let l be the number between A and B. The following inequality holds even if the two lists overlap.

\[
                l(b+2k)\ \geq\ ab.                                      \tag{1}
\]

To prove it, count isosceles triangles by apex and by their unordered base pair in A. For a fixed apex in A, the a−1 other points appear in at most k distance groups. A group of size j contributes at least j−1 equal pairs. Consequently the a apices in A contribute at least a(a−1)−ak such incidences. The perpendicular bisector of each pair in A contains at most two sites of P. All apices together contribute at most a(a−1), leaving at most ak incidences with apex in B.

Group the A targets by distance from each apex in B, and denote their occupied group sizes by t_i. There are at most bl groups, their sizes sum to ab and the sum of their squares is at most ab+2ak. Cauchy–Schwarz gives (ab)² ≤ bl(ab+2ak), proving (1). This is the bisector count of Wu and Peng with the within-A pinned sum bounded above by ak.

Suppose now that the two length lists are disjoint and that k ≥ floor(a/2). If a ≥ b then P determines at least floor((a+b)/2) global distances. Indeed the number is at least

\[
          k+l\ \geq f(k),\qquad f(x)=x+ab/(b+2x).
\]

For a ≥ b and a ≥ 2, the function is increasing for x ≥ floor(a/2). In fact (b+2 floor(a/2))² ≥ 2ab. For even a use (a+b)² ≥ 4ab. For odd a ≥3 use (a+b−1)²−2ab = (a−1)²+(b−1)²−1 ≥0. At an even a the endpoint satisfies f(a/2) ≥ (a+b)/2. At odd a it satisfies f((a−1)/2) ≥ (a+b−1)/2, since 2a ≥ a+b−1. Integrality gives the result in both cases. For a=b=1 the conclusion is immediate.

This proof only requires separation of lengths inside A from lengths between A and B. It puts no restriction on lengths inside B. In particular, if the sites lie in a conjugation-invariant valued subfield of the complex numbers, normalize a minimum-valuation difference to 1 and translate one site to 0. All sites are then integral. Distances within a residue class have squared norm of positive valuation. Distances to another residue class have squared norm of valuation zero. Thus a smallest counterexample cannot have a residue class containing half or more of its points. This applies in every residue characteristic and allows complex conjugation to act nontrivially on the residue field.

For 16 points even a class of size 7 is excluded, assuming the known bound for seven points. Substituting a=7, b=9 and k≥3 gives f(3)=3+63/15>7 and f is increasing there. A larger class is excluded by the majority result. The inference applies to putative 16-point witnesses, not to every subconfiguration cut out of a larger example.

## A field criterion for a distance-separating partition

Suppose K ⊂ C is closed under complex conjugation, and has a valuation invariant under conjugation with residue field k of characteristic two. Suppose conjugation induces the identity on k. Every finite P ⊂ K containing at least two sites and no three collinear sites has pinned distance sum at least |P|²/2.

For every subset S with at least two sites choose a nonzero difference of minimum valuation, translate a site to zero and divide by that difference. Translation and division are Euclidean similarities. All sites become integral and at least two have distinct residues. If y,z are equidistant from a pin p then after reduction (ȳ−p̄)²=(z̄−p̄)². Frobenius is injective in a field. Hence ȳ=z̄. Partition the occupied residue labels into any two nonempty sets. At each pin the two target parts have disjoint positive distance lists. Wu and Peng's real-geometric induction, Theorem 1, equations (1)–(6), now applies. The base configuration of two sites has one positive length at each pin. For n≥3 write a≥b for the part sizes, so a≥2. The induction uses only the larger part A, through T(A,A)≥a²/2, where T(X,Y) sums positive-length counts over pins in X and targets in Y. For the smaller part B the bisector count gives T(P,B)≥ab, including the exact value a when b=1. The singleton has zero internal lengths and never requires an inductive lower bound. The residue field may be infinite. [Wu and Peng, §2](https://hexagonmath.org/pdf/2612.00264v1#page=2)

For example, this applies to F² for a real number field F of odd degree. Since [F:Q] is odd there is a prime of F above 2 with odd ramification index e. With v normalized to have value group Z, v(2)=e. In F(i), the identity (1+i)²=2i forces v(1+i)=e/2 for every extension. Thus the relative quadratic extension at that prime has ramification index 2, has a unique prime above it, and has trivial residue extension. Complex conjugation preserves that valuation and acts trivially on the residue. The same argument works whenever some dyadic prime of F has odd ramification index, regardless of the number-field degree.

Another explicit instance is the rectangular lattice Q+Q√(−d) for a squarefree positive d congruent to 1 or 2 modulo 4. Here is an elementary proof. In the ring Z_(2)+Z_(2)√(−d), with rational denominators odd, put π=√(−d) for even d, and π=1+√(−d) for odd d. Its squared norm has 2-adic valuation exactly one. For z=x+y√(−d), the norm mod 2 is x in the even case and x+y in the odd case. This additive label vanishes precisely when π divides z in the ring. In the even case z/π=y−(x/d)√(−d); in the odd case its coordinates are (x+dy)/(1+d) and (y−x)/(1+d). Clear denominators of the finite set, translate a point to zero and repeatedly divide by π whenever all sites have label zero. This must stop because each division decreases the valuation of the norm of a fixed nonzero difference by one. The two labels then give a nonempty partition with distinct norm parities at every pin. Repeat on subsets and use the same induction.

A general algebraic sufficient condition dispenses with a place on the whole coordinate field. For a given configuration, collect every complex ratio u=(y−p)/(z−p) from distinct targets at equal nonzero distance from p. Put R=Z[u,u⁻¹ for all these u], and J=(u−1 for all u). If J is a proper ideal then the same pinned bound holds. Choose a maximal ideal m containing J. For any subset S with ≥2 sites let M be the R-module generated by its site differences. This module is finitely generated and torsion free over the domain R, and stays nonzero after localization at m. Nakayama's lemma gives M_m/mM_m≠0. The site differences generate this quotient, so translation by a base site gives at least two distinct residue labels. Whenever y,z are equidistant from p, the equality y−z=(u−1)(z−p) shows that y and z have the same label. Any nontrivial cut of the labels separates their pinned palettes. In particular the criterion applies when all these ratios belong to the group generated by a root of unity of prime-power order, since sending that root to 1 in characteristic p gives a unital homomorphism from Z[ζ_(p^r)] to F_p. This sufficient condition fails for the unit Eisenstein equilateral triangle, whose spoke ratios include a primitive sixth root and whose pinned sum is 3.

## Bisector residues in the Eisenstein lattice

Write O=Z[ω], ω²+ω+1=0. At 2 the residue is F₄ and complex conjugation acts as Frobenius. Its norm takes value 1 on every nonzero residue. The preceding field criterion with trivial conjugation cannot apply. Let two sites satisfy y=z+2^t u with u not divisible by 2, and let p be equidistant from y,z. Expanding the squared norms gives

\[
  \operatorname{Tr}((p-z)\overline u)=2^t N(u).
\]

In F₄, multiplication by ū identifies a nonzero direction with 1. The kernel of the trace F₄→F₂ is {0,1}. Thus for t≥1 the residue of p is either z̄ or z̄+ū. For t=0 the possible residues are the other two classes, different from ȳ and z̄. These are necessary local congruences, not assertions that both classes contain actual apices.

For a class j and nonzero residue δ let C(j,δ) count pairs of sites in j whose difference divided by its maximal power of 2 has residue δ. Let n_i be the class sizes and q the number of distinct odd squared distances. If h(m,q) is the minimum of the sum of binomials binom(t,2) over q nonnegative group sizes of total m, then

\[
             n_i h(n_j,q)\le 2C(j,i-j),\qquad i\ne j.
\]

Each pin of class i contributes at least h(n_j,q) equal-length base pairs from j. Only pairs of the indicated direction can have that pin, and each has at most two witnesses. For m=qv+r with 0≤r<q, h(m,q)=(q−r)binom(v,2)+r binom(v+1,2), by balancing the groups. This inequality does not exclude four equally populated residue classes with q at least their common size, when all its left sides vanish. A universal proof is still missing for the Eisenstein lattice as well as for arbitrary real configurations.

## A countermodel to the top residue and bisector tests

There is a strict metric on 16 points with seven positive distances satisfying all of the preceding top-level Eisenstein bisector-residue conditions and the two-witness bound. This is an obstruction to proving the conjecture by those conditions alone. It is not a Euclidean point set.

Let the elements of Z/16Z be the sites. Initially label a pair by its unoriented cyclic step in {1,...,8}. Merge step 2 into the label for step 1, and retain all other labels. Adding 16 to each positive label gives a metric, since each positive length is less than twice the smallest. The four classes modulo 4 each have four sites. The within-class palette is {4,8} and the cross-class palette is {1,3,5,6,7} before the common length offset.

For two sites of even nonzero difference the only equidistant sites are the two solutions of 2p=x+y modulo 16. For an odd difference the new equivalences between steps 1 and 2 produce exactly two witnesses at differences ±1 and ±3, and zero elsewhere. For a mixed base every witness has a residue distinct from both endpoints. For a base within class j the two witnesses for differences 4 and 12 have residue j+2 modulo 4, whereas those for difference 8 have residue j. Identify j with the two-bit label of j in the additive field F₄. The operation j↦j+2 modulo 4 is addition of a fixed nonzero field element δ. The same-class direction can be δ for every base, consistently even with a tree of dyadic residues: put the four sites in a fixed j-class at second and later offsets 0, 2u, 4u and 6u in an Eisenstein lattice, where u reduces to δ. This only realizes the direction labels and does not realize the assigned distances. The accompanying `residue_countermodel.py` checks every pair, triple, and residue restriction.

Any Euclidean planar realization would let the cyclic shift act by a plane isometry, since the distances determine the image of each site relative to any three noncollinear sites. Three collinear sites are already excluded by the strict triangle inequalities. The isometry would fix the centroid and have order 16, so it would be a rotation by 2πk/16 with k odd. Equality of its step-1 and step-2 chord lengths would give cos θ=cos 2θ, which forces the rotation to have order 1 or 3. This contradiction identifies geometric information lost by the counting tests.

## Source checks and the remaining geometric question

I checked the parity split, bisector count, monotonicity argument and induction in Wu and Peng's proof of the rational bound. The core counting argument uses the plane and no three collinear. Its closure under induction uses a partition for every subset. Requiring a single partition of the starting configuration does not suffice. The authors report a Lean verification. I did not independently build it. [Wu and Peng, 3 December 2026](https://hexagonmath.org/2612.00264v1)

I read the source of Yi Yu's rich-circle argument. Under the counterexample assumption, a circle supporting m angles B has |B−B|≤2s+1. If m>3n/4 its difference set is a finite subgroup; the sorted-chord argument then compares a regular grid of chords against the list from an off-circle point. The second argument bounds intersections between pinned lists for circles of different parameters using translates of strictly convex or concave arcs. Its bound on total pairwise overlap is 18H n^(10/3) m^(−8/3), from which the printed threshold K n^(7/8) follows. I found no general circle-existence implication in either argument. The first counting proof and exponent balance support the stated conditional conclusion. This reading is not independent formal verification of the paper. [Yi Yu, 1 December 2026](https://zenodo.org/records/24730456)

A global resolution requires controlling configurations without the separating subset or the specified concentration on a circle, or constructing a finite exact counterexample. The algebraic and bisector criteria above leave both possibilities open.
