# Construction research for Erdős 552(ii)

Date: 2026-12-04. Owner lane: w18. This is a proof-strategy analysis, not a resolution of the Ramsey problem. All derivations below are original within this session unless a source is expressly named.

## Exact construction goal

Write f(n)=R(C4,K1,n). To disprove part (ii), it is enough to find an absolute constant C and n0 such that f(n)>n+sqrt(n)−C for every n≥n0. A C4-free graph G on N vertices with minimum degree δ≥N−n is a certificate for f(n)>N. Thus one seeks graphs of order approximately n+sqrt(n) whose minimum degree is approximately sqrt(n), with only a constant loss.

The familiar projective-plane examples only give such certificates near prime-power orders. The following two results show why naive interpolation between those anchors does not preserve a constant error.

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

Lean formalization in progress: `lean-work/W18Extension.lean`, depending only on `W18Counting.lean` for the exact C4/common-neighbor criterion and local Moore bound.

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

## Scope of achieved work

- New exact generic extension barrier proved on paper and being formalized.
- Explicit deletion bound proved on paper, with a numerical constant and stated range.
- Direct modular-ring interpolation obstruction derived.
- A concrete uniform Sidon construction would suffice for a disproof; no such construction is supplied.
- No proof/disproof of the full552(ii) target is claimed.
