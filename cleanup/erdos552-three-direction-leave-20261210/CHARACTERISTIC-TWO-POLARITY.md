# Characteristic-two polarity graph: direct coordinates and adjustable orders

Continuation of PR #810, support scope even-regular-forbidden-orders generation 25. Parent W9061569 and W103 ownership unchanged. Prior input 23f902d7a78c57de0b6ded6376618232753a9dd5 and CYCLIC-MERSENNE.md. This is a construction at attainable orders, not a proof of the registered H2. The graph is a restriction of the classical affine polarity graph (the relation x+y=uv); no historical priority for the polarity graph or Golomb logarithmic matching is claimed.

## Direct construction

Let K be a finite field of characteristic two, of order Q=2^m (m>=2), q=Q-1, and V=K^* x K^*. Join (x,u) and (y,v) precisely when

    x+y = u v.

It is symmetric. A loop would have u^2=2x=0, impossible. For each y in K^* other than x, there is a unique neighbor in the y-fiber, namely (y,(x+y)/u), and no neighbor in the x-fiber. Thus it is (q-1)-regular on q^2 vertices.

For distinct points A=(x,u), B=(y,v), a common neighbor (z,w) must satisfy x+z=uw and y+z=vw, hence x-y=(u-v)w. If u=v then x=y, contradicting distinctness. Otherwise the only candidate is

    w=(x-y)/(u-v), z=(xv-yu)/(u-v).

The candidate lies in V exactly when x!=y, u!=v, xv!=yu. Substitution verifies both equations. Thus there is at most one common neighbor, equivalently no C4. The leave is precisely equality of first coordinate, second coordinate, or the ratio x/u. Each of these three classes contributes q-1 other vertices, and two different equalities imply the two points coincide. This also derives the exact leave degree 3(q-1) without character or group-ring arguments.

The earlier logarithmic construction is isomorphic to this graph: write original cyclic coordinates (s,t) as multiplicative coordinates (a,b)=(g^s,g^t). Its adjacency to (c,d) is a!=c and b d=(1+c/a)^2/(c/a). Multiplying through gives abcd=a^2+c^2. The map (a,b) -> (a^2,ab) is bijective because squaring is a bijection on a finite field of characteristic two; its images satisfy precisely x+y=uv. Conversely an edge of the direct graph has distinct first coordinates and satisfies the original matching equation. This is an algebraic simplification of the earlier proof, not a second independent graph family.

## Adjustable order construction

For ANY integer l with 1<=l<=q and ANY even integer k with 0<=k<=l-1, take l nonzero first-coordinate labels. On the labels choose a k-regular simple graph H: cyclically number the labels 0,...,l-1 and connect i to i±j modulo l for 1<=j<=k/2. Since k<=l-1, these are k distinct nonzero residues, including when l is even (the antipodal residue is not used). Keep all q second-coordinate vertices of each chosen fiber, and keep a polarity edge only if its pair of labels is an edge of H. Each vertex has exactly one neighbor over each of the k neighboring labels; this graph is k-regular on l q vertices and C4-free because it is a subgraph of the polarity graph.

Consequently for each fixed integer c>=3 there is an unbounded sequence of even degrees k with at least FOUR distinct attainable orders in the registered two-square band. Choose an odd d in {c+4,c+5}, let k=q-d for arbitrarily large m, and for i=3,4,5,6 set e_i=2c+i-d, l_i=k+e_i. We have 1<=e_i<=d since c>=3, and l_i<=q. Therefore each N_i=(k+d)(k+e_i) is attainable by the preceding construction. For i=3,4,5, the coefficient of k in N_i is 2c+i, strictly between the lower 2c+2 and upper 2c+6 band coefficients, hence for all sufficiently large k the required inequalities hold. For i=6, the coefficient equals the upper one, but d>c+3 and e_6=2c+6-d<c+3, so d*e_6 < (c+3)^2; the order is strictly below the upper square and eventually above the lower. The four N_i are distinct (consecutive multiples of q). This does not establish all orders in any band or refute H2.

## Evidence and scope

CharacteristicTwoPolarity.lean directly states a SimpleGraph, common-neighbor uniqueness, exclusion of a copy of cycleGraph 4, exact leave equivalence and one neighbor per other nonzero fiber. The graph-level source is a candidate pending the pinned native compiler; the finite-field existence, degree cardinality and adjustable-order construction are written mathematics, not claimed Lean-checked by this module. The separate exact JavaScript verifier constructs finite fields of orders 4,8,16,32,64 using binary polynomial arithmetic, verifies inverses and finds a primitive generator; checks all degrees, symmetry, every wedge for uniqueness, every unordered vertex pair against the exact leave, and the earlier logarithmic matching under the coordinate isomorphism. Local execution produced 8,362,188 unordered pair checks, 7,944,633 wedges and 278,370 ordered isomorphism checks, all successful. The largest graph has 3,969 vertices. Independent owner review remains necessary. No duplicate filing or root review.
