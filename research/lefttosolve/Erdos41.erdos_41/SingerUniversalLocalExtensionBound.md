# A cubic-span Singer seed limits every B₃ extension on every translated window

There are absolute constants K,η>0 and arbitrarily large m-site B₃ sets A⊂[0,2v), v=(q+1)(q²+1), m=q+1, with the following properties.

* For every ordinary B₃ superset X of A, and every integer interval of length v, at most K sites of X outside A lie in that interval. The interval can be arbitrarily far from A.
* Delete any r≤ηm sites of A before extending. The same uniform bound is max(K,3(r+1)) for sites disjoint from the retained seed.
* Even if the extension is merely weak B₃ in the six-distinct-site sense, every external window containing more than K fresh sites lies entirely in **one** modular translate of the original Singer chart or its negative. Only the ordinary B₃ specialization requires pair-sum uniqueness in the extension.

In particular any infinite ordinary B₃ sequence containing arbitrarily large translated copies of these chosen rows has liminf_X A(X)/X^(1/3)=0. This is an obstruction to unrestricted extension of specified seeds. Neither the choice nor the positions of the new sites follow a graft model.

## Physical pair gaps

Use the random lift in [SingerCubicUniversalGraftLower.md](SingerCubicUniversalGraftLower.md). Every generic positive integer d<v has q/2000 vertex-disjoint representations d=a+b−c−e on four distinct seed sites. Take η=1/10000. All these displacements remain represented after r≤ηm deletions. Denote the full cyclic projective chart by Y⊂G, G=F_(q⁴)^*/Fq^* in multiplicative notation, or equivalently Z/v in additive notation. The nongeneric projective multipliers are contained in S∪C. Here S consists on G of the identity and Y−Y, and C is a union of at most 48 algebraic curves of degree at most four with diagonal multiplicative stabilizers of size at most two. Each component of C satisfies a binomial equation x_i x_j=x_k x_l, one of the three partitions of four conjugate coordinates into pairs. Include inverses in C if necessary by replacing it with C∪C⁻¹. The same degree/stabilizer bounds hold: on its parametrization inversion sends (A,B) to (1/A,1/B), again a Möbius graph of the stated form. We use s≤96 components below.

Take fresh sites in any half-open interval of length v. Their residues form a set D of the same cardinality n. Every pair is adjacent in the sense that its difference lies in S∪C: a generic gap of magnitude between 1 and v−1 would give six distinct members of the superset in a forbidden triple equality. This only requires weak B₃.

## Few curve edges

For x∈D let d_x count y∈D with y∈xC in multiplicative notation. For fixed y,z, their possible common neighbours belong to yC⁻¹∩zC⁻¹. At most 2s² multipliers can translate one component onto another; all other translates give at most 16s² intersection points by Bézout. Counting ordered distinct y,z and bounding common neighbours by n on exceptional translates gives
```
sum_x d_x(d_x−1) ≤ 18s² n²,
sum_x d_x ≤ n+5s n^(3/2) ≤ 6s n^(3/2).
```
At least 3n/4 vertices have d_x≤24s√n. For n>(100s)² choose two such vertices x,y not linked by a curve edge, since each has fewer than 3n/4−1 curve neighbours. Then x−y∈Y−Y. All but at most 48s√n+2 of the remaining vertices are singleton-ratio neighbours of both.

## Singleton triangles and the containing chart

Write x−y=a−b with a,b∈Y, uniquely since Y is cyclic Sidon. If x−z=e−f and y−z=c−d are singleton differences, cyclic B₃ gives equality of multisets from a+c+f=b+d+e. There are only two allowed cyclic cancellations because all three given differences are nonzero. Accordingly z belongs to either x−a+Y or x+b−Y. Both translations are fixed by the edge x,y. Thus when n>(100s)², one translate T of ±Y contains at least (n−48s√n−2)/2>8 vertices of D.

For a point w∉T, at most two vertices of T are singleton-difference neighbours of w. In the positive orientation, rewriting the difference asks for w−t=a+b−c with a,b,c∈Y, c distinct from a,b because w−t∉Y. The unordered pair {a,b} and c are uniquely determined by cyclic B₃: two such representations cross-multiply to equal triple multisets and the negative site must coincide. At most two choices remain for the vertex of T. The negative orientation follows by sign reversal.

There are also at most six curve neighbours of w in T. In one fixed pair partition the translated binomial condition along a translate of the projective chart says
```
L(τ_i)L(τ_j) = κ L(τ_k)L(τ_l),
```
for the projective parameter L and a fixed nonzero κ. The expression is a nonzero homogeneous quadratic in the two coefficients of L, because its two zero pairs in the projective line are distinct and disjoint. Thus at most two chart points work. Inverting the chart or a curve merely inverts κ and interchanges the sides. All components for a fixed partition have the same binomial condition after translation by w; there are just three partitions. A point of D outside T would have to be adjacent to all the >8 vertices already inside, a contradiction. Hence **D⊂T** whenever n>K, where K=10⁸ is valid.

## Lifting the copy and the counting-function trough

For an ordinary B₃ extension X, a translate T=t±Y can contain at most 3(r+1) fresh sites of one v-window. Match each to its unique originating actual site a in the full lift A. For a positive translation the integer y−a takes at most three values congruent to t modulo v, since the window has width <v and A has width <2v. For a negative translation use y+a. In any one such class there are at most r indices whose original a was deleted, and at most one whose original a is retained. Two retained originals would give an equality of two different ordinary pair sums across the disjoint fresh and old sets; B₃ implies Sidon on a nonempty set. Thus the asserted bound follows. The argument is invariant under translating the seed or the window.

With r=0 partition [0,mv) into m windows of length v. Every B₃ superset has at most (K+1)m sites below mv. Since v is asymptotic to m³, its normalized counting function there is O(m^(−1/3)). Equivalently, at a rank no larger than (K+1)m+1 the physical height of an infinite extension reaches at least mv, giving cubic price Ω(m). Infinitely many such seed sizes within one infinite set imply the stated liminf. These conclusions allow any position of the seed because the window bound is uniform over its placement.
