# Construction research for Erdős 552(ii)

Date: 2026-12-04. Owner lane: w18. This is a proof-strategy analysis, not a resolution of the Ramsey problem. All derivations below are original within this session unless a source is expressly named.

## Exact construction goal

Write f(n)=R(C4,K1,n). To disprove part (ii), it is enough to find an absolute constant C and n0 such that f(n)>n+sqrt(n)−C for every n≥n0. A C4-free graph G on N vertices with minimum degree δ≥N−n is a certificate for f(n)>N. Thus one seeks graphs of order approximately n+sqrt(n) whose minimum degree is approximately sqrt(n), with only a constant loss.

The familiar projective-plane examples only give such certificates near prime-power orders. The following bounds show why several direct interpolation strategies between those anchors do not preserve a constant error.

## A. Pure extensions of a diameter-two graph

**Theorem A1.** Let G be C4-free and S a vertex subset such that every two distinct nonadjacent vertices in G[S] have a common neighbor in S. Then every vertex v outside S has at most two neighbors in S.

**Proof.** Suppose a,b,c are three distinct old neighbors of v. Any two of them must be adjacent: otherwise their old common neighbor w, together with v, gives two common neighbors of that pair and hence a four-cycle. In particular a and b are both adjacent to c. They consequently have the two distinct common neighbors c and v, again a four-cycle. Contradiction.

This uses only the old diameter-two property, not a classification of polarity graphs and not old regularity.

**Theorem A2.** Under Theorem A1, if the entire graph has minimum degree at least d and the new set T is nonempty with s vertices, then

\[
s\ge (d-2)(d-3)+1 \qquad(d\ge3).
\]

**Proof.** Every new vertex has at most two old neighbors, so G[T] has minimum degree at least d−2. In every C4-free graph on s vertices, counting ordered length-two paths gives δ(δ−1)≤s−1. Apply this with δ=d−2. For d≤2, the natural-number form uses truncated subtraction and simply gives s≥1.

**Application.** A projective-plane polarity graph has diameter at most two: two nonadjacent distinct points have a unique intersection of their polar lines; this intersection differs from both endpoints, so it is a genuine common neighbor after loops are removed. Thus preserving the old graph intact and adding o(q²) vertices cannot produce a new C4-free graph of minimum degree q−O(1). This blocks pure-addition interpolation between nearby prime-power anchors. It does not block deleting old edges and rebuilding the incidence structure.

Lean formalization verified: `lean-work/W18Extension.lean`, depending on
`W18Counting.lean` for the exact C4/common-neighbor criterion and local Moore
bound. CI run2 checked all nine exported theorems with exit status zero,
no warnings, and only the standard axioms `propext`, `Classical.choice`,
`Quot.sound`. The source SHA256 is
`4697f0bced0515bb7ef87e68356060083bfac89201374f0783214b025dcaeafa`,
checked in evidence commit `9b0090db6273f81e21e8007d4bd7bfcd85387cdb`.
The exact command, toolchain, package commits and receipt are in
`audit/ci/run2/artifact/helper-receipt.json`; stdout is in
`audit/ci/run2/W18Extension.log`. This verifies the generic extension
theorems; the projective-geometric application above remains a separate
paper argument.
The unchanged extension source was also checked successfully in the all-green
run3 at evidence commit `f8f2642b8a5e651c6df6e51b63812c8982f8730f`,
GitHub run `47284446108`.

## B. Vertex deletion loses twice the desired first-order degree

Let G be C4-free on M vertices, with d0≤d(v)≤D. Delete S with t vertices, leaving r=M−t>0 vertices. Write H=G[S] and G'=G[V\S]. The cut satisfies

\[
e(S,V\setminus S)=\sum_{v\in S}d_G(v)-2e(H)\ge td_0-2e(H).
\]

Consequently

\[
\begin{aligned}
r\delta(G')&\le2e(G')\\
&=\sum_{v\notin S}d_G(v)-e(S,V\setminus S)\\
&\le Dr-td_0+2e(H).
\end{aligned}
\]

By the two-path inequality and Cauchy–Schwarz, the average degree of a C4-free t-vertex graph satisfies

\[
\overline d(H)(\overline d(H)-1)\le t-1,
\quad
\overline d(H)\le\frac{1+\sqrt{4t-3}}2\le\sqrt t+\frac12
\]

for t≥1. Hence the exact useful deletion estimate is

\[
\boxed{\delta(G')\le D-\frac{t(d_0-\sqrt t-1/2)}{M-t}.}
\]

For a polarity graph take M=q²+q+1, d0=q, D=q+1. If t=o(q²), then the degree upper bound is

\[
q+1-(1-o(1))\frac tq,
\]

whereas the square-root target is q+1/2−(1+o(1))t/(2q). Thus deleting t vertices with t/q→∞ creates an unbounded deficit. Deleting a carefully chosen subset cannot remove this obstruction: the cut estimate already allows the deleted set to be as internally dense as C4-freeness permits.

### Explicit elementary corollary

If q≥16 and 1≤t≤q²/64, then

\[
\boxed{\delta(G')\le\sqrt{q^2+q+1-t}+1-\frac{t}{5q}.}
\]

Verification:

1. √t≤q/8, and
   \[
   \frac{q-\sqrt t-1/2}{q^2+q+1}\ge\frac{3}{4q}
   \]
   follows from q²/2−5q−3≥0, valid for q≥16. Since M−t≤M, the deletion estimate gives δ(G')≤q+1−3t/(4q).
2. r≥q²−t≥63q²/64, so √r≥7q/8. From q²−r=t−q−1≤t, the identity q−√r=(q²−r)/(q+√r) gives √r≥q−8t/(15q). This remains true when q−√r is negative.
3. Combining gives √r−δ(G')≥13t/(60q)−1≥t/(5q)−1.

Therefore, along any deleted-vertex family with t/q unbounded but t/q²→0, even the **maximum possible** remaining minimum degree falls an unbounded amount below √r. This is a genuine no-go statement for induced-subgraph interpolation, not evidence that the conjecture itself is true.

At the corresponding Ramsey parameter n=r−δ(G'), this also loses an unbounded amount relative to n+√n. For √r≥2, the bound δ(G')≤√r+1 implies √(r−δ(G'))≥√r−1. Therefore the graph's certificate r+1 for f(n) has

\[
(r+1)-(n+\sqrt n)
=\delta(G')+1-\sqrt{r-\delta(G')}
\le3-\frac{t}{5q}.
\]

Thus the deficit in the degree estimate is directly relevant to the exact Ramsey target.

## B2. A budget for deleting and replacing vertices

Let P be a C4-free graph, with original vertex set split into deleted S and surviving R. Let H be C4-free on R together with a new set U, with H[R]=P[R]. Write k(u)=|N_H(u)∩R| for u∈U. Let Z_P(R) be the number of unordered pairs in R having no common neighbor anywhere in P. Comparing counts of old pairs with a common neighbor gives the exact inequality

\[
\boxed{\sum_{u\in U}\binom{k(u)}2
\le\sum_{z\in S}\binom{|N_P(z)\cap R|}2+Z_P(R).}
\]

Indeed, the old centers in R contribute identically in P and H; each unordered old pair can be covered at most once; any new coverage must replace a removed center's coverage or use a pair originally uncovered. This is valid without regularity or a projective-plane assumption.

For a classical orthogonal polarity graph of order q, P has maximum degree q+1 and q+1 absolute vertices. An originally uncovered pair is adjacent with an absolute endpoint. Bounding each absolute point's degree by q gives Z_P(R)≤q(q+1). If |S|=t and |U|=s, then

\[
\sum_{u\in U}k(u)(k(u)-1)\le(t+2)q(q+1).
\]

If H has minimum degree d, C4-freeness of H[U] gives average k≥d−√s−1/2. When this lower bound is at least one, convexity yields

\[
\boxed{s(d-\sqrt s-1/2)(d-\sqrt s-3/2)
\le(t+2)q(q+1).}
\]

For d=q−O(1) and s=o(q²), this forces s≤(t+2)(1+O(√s/q)). Any scheme changing the order substantially while preserving surviving old edges must therefore replace many vertices; arbitrary small local additions cannot repair the degree loss from deletion. This again is a restriction on a construction family, not on all C4-free graphs.

### Quantitative rebuilding cost for a positive order increment

The same inequality gives a sharper statement when the new graph has order
larger than the original graph. Suppose d≥q−C with C≥0, let k=s−t>0, and
assume q−C−√s−1/2≥1 so the preceding convexity estimate applies. Set
a=C+√s+1. Since a²≥1/4,

\[
(q-C-\sqrt s-1/2)(q-C-\sqrt s-3/2)
=(q-a)^2-1/4\ge q^2-2qa.
\]

Consequently

\[
s(q^2-2qa)\le(t+2)q(q+1),
\]

and division by q², followed by t≤s, gives the explicit budget

\[
\boxed{k\le 2+\frac{2s\sqrt s+(2C+3)s+2}{q}.}
\]

In particular, if k≥6 and s≥(2C+3)², then 2C+3≤√s, and q≥1 gives

\[
k/3\le k-4\le3s^{3/2}/q,
\qquad
\boxed{s\ge(qk/9)^{2/3},\quad
t\ge(qk/9)^{2/3}-k.}
\]

For increments k=o(q²) tending to infinity, a surgery of this restricted
kind must therefore introduce and delete many more vertices than the net
increment k (with C fixed and the stated range applying). For example,
an increment k=qL with L=o(q) requires s on the scale of at least
q^(4/3)L^(2/3), whereas the order change itself is only qL. This remains a
barrier only to preserving the induced graph on the surviving old points;
arbitrary edge rewiring is outside its scope.

### A stronger barrier for a small positive increment in odd characteristic

For an orthogonal polarity graph of **odd** prime-power order q, the conic of
absolute points permits an additional rigidity argument. If t old vertices
are deleted, s new vertices are introduced, s>t, the surviving induced graph
is preserved, and the resulting C4-free graph has minimum degree at least
q−C with C≥0, then

\[
\boxed{s\ge\frac{q-1}{2}-C-\sqrt q.}
\]

Thus even an increase of one vertex in the order requires replacing a number
of vertices proportional to q. This improves the preceding pair budget in
the small-increment range; the pair budget is stronger for larger increments.

Here is a complete proof. The classical orthogonal polarity graph in odd
characteristic has three properties used below: maximum degree q+1; every
pair of distinct nonabsolute points has exactly one genuine common neighbor;
and every point has at most two absolute neighbors. The last property follows
because the absolute points form a nonsingular conic and each polar line
meets it in at most two points. Pairs of distinct absolute points also have
exactly one genuine common neighbor.

Suppose for contradiction that
s<(q−1)/2−C−√q. In particular t<s<q/2. Fix a new vertex u. It has at most
s−1 neighbors among the new vertices, so it has at least q−C−s+1 old
neighbors. Write a for the number of absolute old neighbors of u. Every pair
of these absolute points has its old common neighbor in the deleted set:
if that center survived, it and u would form a four-cycle. Each deleted point
is adjacent to at most two absolute points, and therefore can cover at most
one such pair. Hence

\[
\binom a2\le t,\qquad a\le\sqrt{2t}+1.
\]

Let B be the nonabsolute old neighbors of u, and b=|B|. We obtain

\[
b\ge q-C-s-\sqrt{2t}\ge q-C-s-\sqrt q
>\frac{q+1}{2}>t.
\]

For each deleted old point z, make the block B∩N_P(z). Every pair of B occurs
in exactly one block: its unique old common neighbor must have been deleted.
The following elementary linear-space fact now shows that one of these
t blocks contains all b points, since b>t.

**Linear-space fact.** If every pair of distinct points in a b-point set
(b≥2) lies in exactly one of t blocks, and no block contains every point,
then t≥b. To prove this, let M be the b-by-t incidence matrix over the reals.
Each point occurs in r_i≥2 blocks: zero blocks would leave its pairs
uncovered, while one block would have to contain every point. Consequently

\[
MM^T=J+\operatorname{diag}(r_i-1).
\]

For every nonzero real vector x, the associated quadratic form is
(∑x_i)²+∑(r_i−1)x_i²>0. Thus MM^T has full rank b, forcing t≥b.

Choose a deleted center z(u) containing all of B. Distinct new vertices
cannot choose the same center. Indeed, their two subsets of its at most
q+1 old neighbors both have integer cardinality greater than (q+1)/2.
Because q is odd, each has at least (q+3)/2 points, so their intersection
has at least two points. Those two old points and the two new vertices
would form a four-cycle. Hence u↦z(u) is an injection from the s new
vertices into the t deleted points. This contradicts s>t and proves the bound.

The argument uses the conic structure in odd characteristic. In even
characteristic, the absolute points lie on a line and the nucleus is adjacent
to all of them, so the estimate binom(a,2)≤t is not valid. No even-q analogue
is asserted here.

## C. Modular-ring interpolation fails in its simplest form

For a finite commutative ring R and a subset X whose distinct differences are units, define a graph on X×R by

\[
(x,y)\sim(x',y')\quad\Longleftrightarrow\quad
(x,y)\ne(x',y')\ \text{ and }\ y+y'=xx'.
\]

Each vertex has degree at least |X|−1. The graph is C4-free: two common-neighbor equations subtract to (x−x')z=y−y'. If x=x', distinct vertices make this impossible; otherwise invertibility determines z uniquely, and then its second coordinate is determined.

For R=Z/mZ, the condition on X forces injection into Z/pZ for every p|m. Hence |X|≤p_min(m). When m is composite, p_min(m)≤√m, so this graph has degree/√order at most approximately sqrt(p_min(m)/m)≤m^(−1/4). This becomes far too sparse. Simply replacing the finite field in the affine polarity construction by an arbitrary cyclic ring cannot fill the prime-power gaps at the required density.

This barrier applies to the unit-difference restriction, not all graphs over rings; more sophisticated constructions could evade it.

## D. An exact Sidon-set sufficient condition

Let A be a Sidon subset of a finite abelian group Γ, in the unordered-sum sense. Define G on Γ by x~y iff x≠y and x+y∈A. Then δ(G)≥|A|−1. A four-cycle would yield a+c=b+d with distinct alternating edge labels; the Sidon condition forces either opposite vertices equal, a contradiction. Thus G is C4-free.

It follows that a uniform construction, for every sufficiently large integer N, of an N-element abelian group with a Sidon set of size at least √N−C would yield the required uniform Ramsey lower bound (adjusting C by a fixed integer to absorb the missing loop and floors). This is a precise remaining constructive lemma, not established here. Existing finite-field Sidon examples only supply sparse families of N, so they reproduce the same interpolation obstruction.

More explicitly, take k=⌊√n⌋−⌈C⌉−2 and N=n+k for large enough n that k≥0. Then the sum graph has minimum degree at least k, so f(n)>N≥n+√n−⌈C⌉−3. Taking a slightly larger fixed constant gives a direct negation of part (ii).

Prime powers themselves have arbitrarily long gaps: for a proposed length L, choose distinct primes p_i,r_i for 1≤i≤L and use the Chinese remainder theorem to arrange x+i≡0 mod p_i r_i. Every x+i then has at least two distinct prime factors. Consequently finite-field anchors with a fixed-width q-window cannot cover all sufficiently large orders merely by selecting a different prime power.

## E. An all-orders graph formulation, with explicit constant losses

The Sidon condition above is sufficient, but the unrestricted graph analogue
is essentially equivalent to a disproof of552(ii). The equivalence does not
assume a particular algebraic construction.

Suppose first that some natural c has the property that every sufficiently
large order N admits a C4-free graph with minimum degree at least
floor(√N)−c. For a sufficiently large n, set m=floor(√n), k=m−c and
N=n+k. These are nonnegative, and floor(√N)≥m, so the graph has minimum
degree at least k=N−n. It follows that

\[
f(n)>N=n+\lfloor\sqrt n\rfloor-c>n+\sqrt n-(c+1).
\]

Conversely, suppose f(n)>n+√n−C for every sufficiently large n, with C>0.
Put K=ceil(C). For sufficiently large N, let m=floor(√N) and
n=N−m+K+2. Since N≥m²,

\[
n\ge m^2-m+K+2\ge(m-1)^2,
\]

and hence, when m≥1,

\[
n+\sqrt n-C\ge N-m+K+2+(m-1)-C
=N+K+1-C\ge N+1.
\]

Thus f(n)>N. The Ramsey threshold characterization supplies a C4-free
graph on exactly N vertices whose minimum degree is at least
N−n=m−K−2. We have therefore obtained high-minimum-degree graphs at
**every** sufficiently large order, with only a fixed additional loss.

In particular, a construction at only a sparse sequence of orders cannot
alone disprove552(ii): some mechanism must fill all sufficiently large
orders up to a bounded error. This paragraph is an exact reduction, not a
construction of those missing graphs.

The entire equivalence is now verified in `lean-work/W18AllOrders.lean`.
All seven exported theorems passed CI run3, GitHub run `47284446108`, at
evidence commit `f8f2642b` (full commit and exact commands are recorded in
`audit/ci/run3/artifact/helper-receipt.json`). The checked source SHA256 is
`213d66700bfeb4662305325470c9cc1536a7bc0985ee1e4b89ea54deb6891667`.
Every axiom report contains only `propext`, `Classical.choice`, and
`Quot.sound`; there are zero placeholders and no custom axioms.
This is a proved equivalence with an explicit existential graph condition,
not a proof that this condition holds or fails.

## Scope of achieved work

- Exact generic extension barrier verified in Lean, including the weaker zero-codegree hypothesis and diameter-two corollaries.
- Explicit deletion bound proved on paper, with a numerical constant and stated range.
- Mixed deletion/replacement pair budget and a sharper odd-q conic surgery bound proved on paper. A separate agent checked the strict inequalities, pair coverage and two-neighbor intersection argument and found no gap under the stated geometry and preservation hypotheses.
- Direct modular-ring interpolation obstruction derived.
- A concrete uniform Sidon construction would suffice for a disproof; no such construction is supplied.
- The exact equivalence with uniform high-minimum-degree graphs at all large orders is verified in `lean-work/W18AllOrders.lean`, with both constant losses explicit. Neither equivalent statement is asserted.
- No proof/disproof of the full552(ii) target is claimed.
