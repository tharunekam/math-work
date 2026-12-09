# Defect vertex covers and the six-neighbor fan

**Written mathematical result, not yet kernel-checked.** In the original canonical optimizer with $n\ge23801$, put $D=\operatorname{diam}(A)\ge160$, $R=1+8/D\le21/20$. Let $G$ be the graph of all distinct pairs at distance at most $R$, and $H\subseteq G$ the graph of those pairs at distance strictly greater than 1. If the original optimizer has no exact unit triangle, then every vertex cover $B\subseteq A$ of $H$ satisfies
$$
5|B|\ge2|E(G)|+4-4n>n+4.
$$
In particular a sufficient quantization condition tolerates up to $\lfloor n/5\rfloor$ exceptional sites instead of $\lfloor n/19\rfloor$ or $\lfloor n/14\rfloor$. No connected completion or change of optimizer is involved.

## Face supply

The same original-optimizer density and lens bounds as NEAR-FACE-PACKING.md give $e=|E(G)|>5n/2$. The short graph is a straight-line plane graph of degree at most six. Count bounded faces with exactly three distinct boundary edges. The Euler and edge-side incidence argument of W57.FacePacking.face_supply (choose the discarded face to be the unbounded face) supplies at least $2e+4-4n$ such faces. Call this family $\mathcal F$.

The three boundary edges form a three-cycle. The cycle is noncollinear, since three distinct collinear one-separated sites have diameter at least two. Its closed triangle contains no other site: for $x=\sum_{i=1}^3\lambda_i v_i$ in the triangle,
$$
\sum_i\lambda_i|x-v_i|^2
=\sum_{i<j}\lambda_i\lambda_j|v_i-v_j|^2
\le R^2/3<1.
$$
If $x$ were a further site this would contradict unit separation. Planarity prevents any additional edge inside. A bounded face with just those three boundary edges must be the interior of their cycle: a face on the exterior side would either be unbounded or have a further boundary edge (Jordan separation for a finite straight-line plane drawing). Isolated boundary points cannot separate an open planar region. Thus each counted face is an actual triangle, and distinct counted faces have disjoint interiors. At a vertex, each such triangular face occupies one gap between consecutive incident edge rays.

Write $d_F(v)$ for the number of these faces at $v$. Then $d_F(v)\le\deg_G(v)\le6$. If $d_F(v)=6$, there are exactly six neighbors $w_1,\ldots,w_6$ cyclically, and every consecutive gap is occupied by one of the counted faces. Their six angles at $v$ sum to $2\pi$.

## Charge on the defect cover

Suppose $A$ has no exact unit triangle. Every triangular face has a nonunit edge, so meets the vertex cover $B$. Give each $v\in B$ incident to a face $F$ a charge $1/|B\cap V(F)|$. The total charge is $|\mathcal F|$. A vertex $v\in B$ with $d_F(v)\le5$ receives at most five.

If $d_F(v)=6$ and one neighbor $w_i\in B$, the two distinct triangular faces on either side of $vw_i$ each contain at least two bad vertices. Therefore the charge at $v$ is at most $4+1/2+1/2=5$.

It remains to exclude a full six-face fan with all $w_i\notin B$. Each side $w_iw_{i+1}$ is short with both endpoints outside the cover, hence has length exactly 1. Write $a=|v-w_i|\ge1$, $b=|v-w_{i+1}|\ge1$. By the cosine rule the gap angle $\theta_i$ satisfies
$$
\cos\theta_i=\frac{a^2+b^2-1}{2ab}\ge\frac12,\qquad
a^2+b^2-ab=(a-b)^2+ab\ge1.
$$
Equality holds only when $a=b=1$. Each triangular gap angle is at most $\pi/3$; since their sum is $2\pi$, equality holds in all six. Their faces are exact unit triangles, a contradiction. Thus each bad vertex receives at most five. Summing proves $|\mathcal F|\le5|B|$ and the claimed inequality.

## Arithmetic consequence

For any positive integer $q<D^2/(16D+64)$, suppose that outside a set of at most $\lfloor n/5\rfloor$ exceptional sites all short squared distances are integers divided by $q$. The scalar cutoff in W57.NearUnitQuantization.short_side_eq_one makes every short edge outside this set a unit edge. Intersect the exceptional set with $A$ to obtain a vertex cover of $H$, a contradiction in a triangle-free optimizer. The denominators can even vary across short pairs provided each obeys the strict cutoff.

A weaker $6|B|\ge2e+4-4n$ follows directly from the abstract indexed face-supply interface: a face at a vertex consumes two neighbor incidences, each edge belongs to at most two indexed faces, and the degree bound is six. The improvement to five needs the actual cyclic fan and cosine rule; abstract indexed triples alone cannot establish it.

## Scope and next steps

The result strengthens the conditional quantization theorem and gives a new necessary condition on any original triangle-free optimizer. It does not establish that a qualifying vertex cover exists, nor does it exclude the remaining high-defect configurations. It uses the exact hypotheses of the previously recorded near-face edge count; the written proof still needs formal verification, particularly the triangular-face cyclic order and equality in the cosine inequality.

The companion Lean candidates independently improve the existing matching and exceptional-site adapters from n/19 to n/14 by using the development-checked near-face theorem, with an explicit generalized packing adapter. These are source candidates only; no native acceptance is claimed.
