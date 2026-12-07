# Ternary Cayley reduction and projective forbidden configurations

This is a written ZFC reduction of the original Erdős 595 question, not a solution of it. It builds on the exponent-four lift and disjoint-support reduction already on this branch. The ternary lift is slightly different: it deliberately introduces affine-line triangles.

## 1. Exact exponent-three lift

For any simple graph G on V, let A be the direct sum of copies of F_3 indexed by V. Write e_a for its coordinate vectors. Set S = {e_a-e_b : ab is an edge of G}, and X = Cay(A,S). Every direction has a unique ordered representation r_ab = e_a-e_b; its negative is r_ba. The map a -> e_a embeds G as an induced subgraph.

The following elementary identity is the only additional exception to the exponent-four root calculus. For distinct nonzero roots r_ab, r_cd, their difference is a root exactly in one of three mutually exclusive cases:

* a=c, with b != d: r_ab-r_cd = r_db;
* b=d, with a != c: r_ab-r_cd = r_ac;
* a=d and b=c: r_ab-r_cd = r_ba.

Indeed a single same-sign overlap cancels one coefficient pair. A single cross overlap instead produces three nonzero coordinates (since 2 is nonzero mod 3). With no overlap there are four nonzero coordinates. Two cross overlaps give the exceptional reverse case; two same-sign overlaps mean the roots coincide. This exhausts the possibilities.

Translate any triangle to contain 0. The two other vertices are roots r and s. If they are reverse roots, the triangle is the entire affine line {0,r,-r}. Otherwise they share their head or tail, and the third direction is the root between their remaining indices. The three directions, considered as unordered pairs of base indices, are exactly the edges of a triangle of G.

**K4-freeness is preserved and reflected.** Suppose 0,r,s,t are a four-clique of X. If s=-r, no third distinct root t is adjacent to both r and -r: it would have to share a head or tail with each, but either the two required heads (or tails) disagree, or t has identical head and tail. So no two of r,s,t are reverse roots. Every pair must share a head or tail. Three distinct ordered pairs with this property all have the same head or all have the same tail (if the first pair shares its head but has different tails, the third must have that head). Their three distinct other indices and the shared index form a four-clique of G. The converse follows from the induced embedding.

**Countable edge-coverability is preserved and reflected.** Given a triangle-avoiding edge colouring c of G, colour each lifted edge xy of direction +/-r_ab by the pair (c(ab), b(x,y)), where i is the smaller of a,b in a fixed well-order of V and b(x,y) is 1 if both x_i and y_i are nonzero, and 0 otherwise. This is independent of orientation. In an affine-line triangle the three i-coordinates are 0,1,2, so exactly one edge has bit 1. A noncollinear triangle has the three base directions of a triangle of G, whose c-colours are not all equal. Thus this is an avoiding colouring of X. Restriction to the embedded copy of G proves the converse. A finite r-colour cover lifts to at most 2r colours.

Consequently Erdős 595 is equivalent to existence of a K4-free, non-countably-coverable Cayley graph on an elementary abelian group of exponent three, even restricting the connection set to roots of a free basis. The restriction is exact in ZFC. Exponent two cannot work at all: in an elementary abelian two-group, a triangle translated to 0,u,v extends to a four-clique 0,u,v,u+v. Hence exponent three is the least possible nontrivial exponent for this type of Cayley reduction.

**Exact common-neighbour formula.** For the edge 0,r_ab in X, the common neighbours are -r_ab and, for each common neighbour c of a,b in G, the two roots r_ac and r_cb. The root difference identity proves both completeness and distinctness. Thus the common-neighbour set is in bijection with a singleton plus two copies of G.commonNeighbors(a,b). This is a set bijection, not just a finite counting formula. Translation gives the same description at every lifted edge.

A subtle limitation: no exponent-three Cayley graph with at least one edge has a *translation-invariant* triangle-avoiding edge colouring, regardless of how many colours are allowed. The affine line {x,x+r,x-r} has all its undirected edges translates of one another. The bit in the preceding construction is therefore essential. Translation-invariant colourings cannot stand in for arbitrary ones on this class.

## 2. Exact projective geometric obstruction

Let A now be any F_3-vector space, and D a set of one-dimensional subspaces. Let X_D be the Cayley graph with connection set the union of their nonzero elements. For a nonzero vector u write [u] for its direction.

X_D is K4-free if and only if D contains neither of the following configurations:

1. All four points of any projective line (the four one-dimensional subspaces of a two-dimensional linear subspace).
2. The six directions [u], [v], [w], [u-v], [u-w], [v-w] for any linearly independent u,v,w.

For necessity, a full projective line makes its underlying affine plane a complete graph on nine vertices; the six directions in (2) make 0,u,v,w a clique. For sufficiency translate a purported K4 to 0,u,v,w. Their span has rank at least two (a one-dimensional affine line has only three points) and at most three. In rank three the displayed six directions give (2); they are distinct by independence. In rank two, if even one direction in the plane is missing, the three cosets of that one-dimensional subspace form independent parts of size three, precluding a four-clique. Thus all four directions must occur, giving (1).

In particular every noncollinear triangle of a K4-free ternary Cayley graph lies in an induced complete tripartite graph K_(3,3,3): its three directions are distinct points of the same projective line, exactly those three are present, and the fourth is absent. The cosets of the missing direction in its affine plane are precisely the three parts.

## 3. A direction-hypergraph target and its exact limitation

On D take the 3-uniform hypergraph P(D) whose hyperedges are triples of distinct collinear projective points (contained in a common two-dimensional vector subspace). If P(D) has a countable vertex colouring with no monochromatic hyperedge, then X_D has a countable triangle-free edge cover: colour each edge by the colour of its direction, together with the same two-valued line marker as above, using the least nonzero coordinate of that direction in a fixed basis of A. A noncollinear triangle uses three distinct collinear directions and is separated by the first colour; an affine-line triangle is separated by the bit. Thus a witness must have a direction hypergraph of uncountable chromatic number.

In the free-root case of section 1, the projective points are indexed by unordered edges of G. Three distinct such points are collinear exactly when they are the directions of a base triangle. To see this, choose nonzero representatives r,s from two directions; a third distinct point in their span is [r+s] or [r-s]. Changing the sign of s reduces to the root difference identity. The reverse-root exception is excluded by distinctness. Hence P(D) is exactly the base edge/triangle hypergraph. In this class the direction-colouring test is an equivalence, not merely a necessary condition.

This provides an exact alternative geometric research formulation of the root-restricted problem: choose a subset of the free-root directions avoiding full projective lines and the rank-three tetrahedral configuration above, with an uncountably chromatic collinear-triple hypergraph. It does not provide such a set. For arbitrary D, uncountable chromatic number of P(D) alone has NOT been proved sufficient to make X_D Ramsey: a countable edge colouring can depend on the affine translate, and the invariant-colouring shortcut is false even for a single direction. Investigate that obstruction before treating arbitrary projective configurations as witnesses.

## 4. Reproducible finite audit

The accompanying standard-library Python script checks the root-difference table on all 900 ordered pairs of roots of six coordinate symbols; all 8,192 subsets of the 13 projective points in F_3^3 against the exact K4 forbidden-configuration criterion; and all 64 base graphs on four vertices for the common-neighbour formula, K4 reflection and the line-marker colouring. The observed output was:

    root pairs 900: not_root 630, shared_head 120, reverse 30, shared_tail 120
    projective points 13, lines 13, tetrahedral masks 234, actual K4 masks 247
    direction subsets: K4-free 3862, contains_K4 4330
    base graphs 64, common-neighbor checks 384, rooted triangle checks 31104

The finite audit supplements the general algebraic proofs; it is not a Lean receipt. The exact upstream root remains unproved, and no submission is authorized by this note.

Source context: the original finite analogue is Folkman / Nešetřil–Rödl. Shelah's consistency theorem (Sh:289, section 5) does not yield a ZFC witness; the identical first question in Erdős 1174 is recorded as not disprovable. No new set-theoretic assumptions are used here.
