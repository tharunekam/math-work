# The regular paired-parity family is optimal under every full-direction replacement

For every even `n=2k>=4`, the graph `G_n` in
`regular-star-odd-edit-obstruction.md` is not only optimal under changes
to one vertex star. It is also optimal under replacing **all edges of
any one coordinate direction**, with all other directions fixed:

* no such replacement increases the edge count;
* every changed equal-count replacement strictly increases degree energy.

This is an ordinary proof for the entire family. The independent finite
direction checks by the geodesics worker for n=4,6,8 agree with it. It
does not assert global edge-count optimality for general n and does not
obstruct a subquadratic-defect conclusion: this family's defect is
negative and only of order `2^n n`.

## 1. Construction and the four-coordinate core

Pair the coordinates. In pair j, put
`p_j=x_(j,0)+x_(j,1)` in F2 and retain in the starting graph F_n the
single direction with label `b=sum_(l!=j) p_l`. Add the explicit missing
perfect matching L_n from the cited construction; it uses only the
first two coordinate pairs. The resulting graph is `(k+1)`-regular
and square-free.

Write the first four coordinates as `a0,a1,b0,b1`, with
`p=a0+a1`, `q=b0+b1`, and let e be the total parity of the remaining
coordinates. The core starting graph F_(4,e) selects label `q+e` in
pair a and label `p+e` in pair b. Hence

\[
F_{4,e+1}=Q_4\setminus F_{4,e}.
\tag{1}
\]

The added core matching L_e is defined by

\[
h=a0+b0+pq+e(p+q).
\]

For h=0 take the omitted a-direction, of label `1+q+e`; for h=1 take
the omitted b-direction, of label `1+p+e`. This is a perfect matching
disjoint from F_(4,e), as proved in the original construction. Thus

\[
G_{4,e}=F_{4,e}\cup L_e
\]

is a 3-regular, square-free graph on Q4. Its 24 edges contribute 72
square-edge incidences to 24 faces, so every core face has exactly
three edges. Fixing all outside coordinates in G_n leaves precisely
one of these two core graphs, according to e.

## 2. Replacements in one of the first four directions

Fix a core direction i. Under its facet splitting, no outside-core
horizontal edge is present in both facets: flipping i reverses the
selected label in every outside pair, and the added matching uses no
outside direction. The facet-intersection graph therefore splits into
independent eight-vertex blocks, one for each setting of the outside bits.

Within a core block, let V denote the sites whose i-edge is retained.
Every core vertex has degree three. At a site x, the sum of its degrees
in the two horizontal Q3 facets is therefore

```
6 - 2*1_V(x).
```

Every mixed core face has three edges. If both of its vertical sites
belong to V, it has exactly one horizontal edge; if exactly one belongs
to V, it has both horizontal edges. Two missing vertical sites cannot
be adjacent, because then the face would have at most two edges.

Let J be this block's facet intersection. At a retained site x, each
of its three transverse neighbors contributes one to the sum of the
two horizontal degrees, plus one more exactly when it is a missing
vertical site. Since the degree sum is four, x has exactly one missing
neighbor, and its J-degree is one. A missing vertical site has three
retained neighbors and J-degree three. Thus J is a disjoint union of
three-leaf stars.

Counting incidences gives six retained and two missing sites: if their
numbers are v and 8-v, then `v=3(8-v)`. Consequently

\[
J\cong K_{1,3}\sqcup K_{1,3},
\qquad \alpha(J)=6.
\]

The current vertical set has exactly this maximum size. Summing over
the blocks proves that, for each core direction, both the current
edge count and the maximum allowed count are

\[
\frac34\,2^{n-1}.
\tag{2}
\]

## 3. Replacements in any outside direction

Now fix a direction i outside the first four coordinates. Such a
direction exists only for n>=6. Its retained edges come entirely from
F_n, so exactly half its sites are retained.

Flipping i toggles the outside parity e. On any core block inside its
facet-intersection graph, the two horizontal core graphs are G_(4,e)
and G_(4,e+1). Because L_e is disjoint from F_(4,e), equation (1) shows

\[
L_e\subseteq F_{4,e+1}
\subseteq G_{4,e+1}.
\]

It is also contained in G_(4,e). Therefore the intersection contains
the entire perfect matching L_e on that block. Take this matching on
every fixed-outside core block. The result is a perfect matching of
all `2^(n-1)` sites in the facet intersection.

Any independent set contains at most one endpoint of each of those
matching edges, so its size is at most `2^(n-2)`. The current vertical
set already has that size and is legal. Hence every outside direction
also has the maximum possible count:

\[
\alpha(J_i)=2^{n-2}.
\tag{3}
\]

No matching optimization theorem is required; the displayed matching
itself certifies the upper bound on independence number.

## 4. Equal-count energy changes

All edges in one ambient coordinate direction form a matching. An
equal-count replacement removing t current direction edges and adding
t different direction edges affects 2t distinct removed endpoints and
2t distinct added endpoints. These two collections are disjoint.

Since G_n is d-regular with `d=k+1`, the degree-energy change is exactly

\[
2t\bigl((d-1)^2+(d+1)^2-2d^2\bigr)=4t.
\]

It is positive for every changed equal-count replacement. Equations
(2)-(3) exclude any edge-count increase, completing the full-direction
lexicographic optimality proof.

## 5. What this strengthens, and what it does not

The original family satisfies

\[
\rho(G_n)=\frac12+\frac1n,\qquad
D(G_n)/2^n=-(n-4)/8,
\]

is globally minimum-energy at its fixed edge count, and is at distance
at least `(n-sqrt(n)-2)2^n/4` from every odd-face graph. Its signed
operator norm is at least `n-2`, although regularity gives `S_G 1=2*1`.
The present proof shows that adding full-direction optimality to its
previous star conditions does not remove these odd-face/operator-norm
obstructions.

Its degree variance is zero, its density surplus tends to zero, and
no global edge-count extremality is asserted beyond the separately
proved Q4 case. It is therefore not a counterexample to the root
conjecture, to a global-extremizer variance theorem, or to a
density-qualified subquadratic-defect bound.
