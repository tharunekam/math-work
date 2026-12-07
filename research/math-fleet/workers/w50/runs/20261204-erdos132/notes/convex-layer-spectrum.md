# Rare distances when the total distance count is sublinear

Write $n=|A|$ for the size of a finite planar set, $s$ for its number of distinct positive distances, and $R$ for the number of distances occurring between one and $n$ unordered pairs. Fix a realized distance $d$ with at most $j$ strictly larger realized values. The candidate proves
$$
m_A(d)\le(4j+1)(j+1)(2s+1).
$$
In particular, every fixed number of the largest distances has multiplicity $o(n)$ whenever $s=o(n)$. For expanding sets, those finitely many distinct distances eventually exist and the number of rare distances tends to infinity.

## Geometric argument

The upstream proof of Altman's theorem gives $\lfloor |C|/2\rfloor\le s(C)$ for each strictly convex set $C$. Take the vertices of a convex layer, omitting points in the convex hull of the others. Every selected point remains extreme when restricted to that layer because convex hull is monotone under inclusion. Since $s(C)\le s(A)$, the layer has at most $2s+1$ points. Adding the first $j+1$ layers gives a set $B$ of at most $(j+1)(2s+1)$ points.

The published second reduction shows that a point surviving $j+1$ peel steps has at least $j+1$ distinct distances exceeding its distance to any other given point in $A$. Consequently every pair at distance $d$ lies in $B$, and its unordered multiplicity is identical in $A$ and $B$. Restricting to $B$ can only lower its upper rank. The published bound for that rank gives $m_B(d)\le(4j+1)|B|$, proving the formula.

If at least $k$ distances occur and $(4k-3)k(2s+1)\le n$, all top $k$ distances are rare. Putting $k=R+1$ contradicts the definition of $R$ whenever its two hypotheses hold. In the case $s<R+1$, the two-anchor inequality gives $n-2\le 2s^2$. Together these cases yield the uniform bound
$$
n\le 2+(4R+1)(R+1)(2s+1).
$$

## Scope and provenance

The unrestricted conjecture includes families whose distance count stays proportional to the number of sites. This argument settles the sublinear-spectrum case at the level of the geometric proof. The numerical coefficient uses the bound already formalized upstream. Related work gives stronger constants stated in terms of the size of the convex layers. The new source composes the published Lean inputs directly and awaits an exit-zero stock receipt.

- The exact dependency revision of open-math-agents is [18dcc64c89eaed963cd5cda9ae411e51806e4fd5](https://github.com/lefttosolve2/open-math-agents/commit/18dcc64c89eaed963cd5cda9ae411e51806e4fd5).
- The published Lean proof of the convex polygon estimate is [the Altman proof](https://github.com/lefttosolve2/open-math-agents/blob/18dcc64c89eaed963cd5cda9ae411e51806e4fd5/proofs/erdos-132.R1.H1.R1.H1.lean).
- The localization, upper-rank multiplicity bound and two-anchor bound are in [the second reduction](https://github.com/lefttosolve2/open-math-agents/blob/18dcc64c89eaed963cd5cda9ae411e51806e4fd5/reductions/erdos-132.R2.lean).
- The earlier literature and subsequent quantitative layer arguments are recorded in [Clemen, Dumitrescu and Liu](https://arxiv.org/abs/2505.04283) and the [convex-layer research notes](https://erdosproblems.ai/wiki/research/erdos_132/layers_and_obstructions).
