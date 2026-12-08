# A maximum subgraph whose complementary edges also avoid squares

Let f(n) be the unrestricted maximum number of edges in a square-free
spanning subgraph of the n-cube. Let b(n) be the corresponding maximum
under the additional requirement that the subgraph meet every coordinate
square. The proposed assertion is f(n)=b(n) for every n.

## A discrete upper bound on b(n)

Give an edge sign +1 if kept and −1 otherwise. At v define
h(v)=2d(v)−n, the sum of incident edge signs. In the sum of h(v)²,
each vertex contributes n diagonal terms. Every unordered pair of
incident edges belongs to one coordinate square. For a square with
edge signs a,b,c,d cyclically, the sum of its four adjacent products
is ab+bc+cd+da=(a+c)(b+d). This is +4 on an empty or a full square,
−4 on a square with precisely two opposite edges, and zero otherwise.
Writing D for the number of empty squares minus the number of
two-opposite-edge squares, a square-free graph consequently satisfies

    Σ_v h(v)²=n 2^n +8D,      Σ_v h(v)=4m−n 2^n,

where m is its number of edges. Under the two-color requirement D≤0.
Let a be the greatest integer no larger than √n congruent to n modulo
2, and put c=a+2. Since h(v) has that same parity,
(h(v)−a)(h(v)−c)≥0 for every vertex (including negative fields).
Summing yields

    b(n) ≤ floor[2^(n−2) (n+(n+ac)/(a+c))].

This is a lattice sharpening of the square-root bound. The two-point
inequality and its use for odd-square graphs are classical.

## Exactly what the claim means in dimension eight

Here a=2 and c=4, giving b(8)≤floor[64(8+16/6)]=682. There exists
an odd-square construction on 682 edges, so b(8)=682. Zhou et al.
prove 682≤f(8)≤683. Consequently the assertion in dimension eight is
equivalent to f(8)=682. If a 683-edge example exists, it necessarily
has an empty square and it disproves the proposed assertion even
without restrictions on the number of coordinates changed.

More generally in this dimension,

    D=3m−2048 + Σ_v (d(v)−5)(d(v)−6)/2.

This follows by expanding 4(d−5)(d−6)=(h−2)(h−4). In particular at
m=683 one has D≥1, with equality exactly when all degrees are 5 or
6. With only these two degrees the number of degree-six vertices on each
parity side would be 43, since each side has 128 vertices and degree
sum 683. None of this rules out such a hypothetical graph.

The published odd-square maxima in dimensions six and seven are 132
and 304. They match the unrestricted maxima there.
[Minamoto, arXiv:2603.29127v5](https://arxiv.org/abs/2603.29127v5)
[Zhou et al., arXiv:2611.27284v2](https://arxiv.org/abs/2611.27284v2)

## Exact obstruction to an induction with the two opposite facets fixed

Identify the opposite facets orthogonal to coordinate i with two copies
of Q_(n−1), and write H0,H1 for their fixed retained-edge sets.
Let P=H0∩H1 and Z=E(Q_(n−1))∖(H0∪H1). A set S of vertices of
Q_(n−1) designates the sites where the vertical matching edge is kept.
A crossing square is full exactly when an edge of P has both endpoints
in S. A crossing square is empty exactly when an edge of Z has neither
endpoint in S. Thus square-free completion means that S is independent
in P, and bichromatic completion additionally requires S to be a
vertex cover of Z. A parity side satisfies both conditions, but the
required cardinality for an optimal square-free completion is α(P).

The previously verified 126-edge example in Q6 has a unique empty
square, with all other squares bichromatic. Choose either coordinate
of that empty square for i. Then both fixed facets meet every internal
square and have no full square. The strict Hall certificate proves that
the displayed S is the unique maximum independent set in P, while the
empty crossing square shows S does not cover Z. Thus even two already
bichromatic opposite facets can have no bichromatic completion
attaining their optimal unrestricted completion size.

This rules out a universal equal-cardinality repair with the other
facets fixed. The example has fewer edges than f(6), and the
two-coordinate repairs of this particular example do not supply a
statement for all global optima. No argument proving f(n)=b(n) in
general, or hypercube counterexample establishing a strict gap, was
obtained in this audit.

## Exact exchange cost for adding sides of one empty square

Let S be empty in a square-free graph H. For each direction k outside
the two directions of S, form A_k⊆E(S) from those sides e such that
the square spanning e and direction k has all three edges other than
e in H. Because the opposite translate of S is itself square-free,
|A_k|≤3. For a proper subset X of E(S), insist that the only absent
edges being added are X and allow deletions anywhere in H. The minimum
number of deletions that restores square-freeness is exactly

    Σ_k ν(A_k∩X),

where ν denotes the maximum size of a matching in the indicated
subgraph of the four-cycle S.

Indeed any square other than S meets E(S) in at most one edge, and S
itself stays incomplete. The only squares that become full on adding X
are precisely the blockers indexed by e in A_k∩X. For fixed k each
blocker can be broken by deleting its own translated horizontal edge
or one of the two k-connectors at its endpoints. The translated edge
is private to that blocker and can always be replaced in a hitting set
by an endpoint connector. A minimum set of connectors is thus a minimum
vertex cover on S of A_k∩X; its size equals ν by bipartiteness. The
edge pools for distinct k are disjoint, so their costs add.

In particular a global maximum with an empty S must satisfy
Σ_k ν(A_k∩X)≥|X| for every one of the fourteen nonempty proper
subsets X. The inequalities are compatible with a strict penalty for
every such move. For example, in Q6 fix S in coordinates 1,2.
Let A_3,A_4 consist of the two sides in direction 1, and A_5,A_6
the two sides in direction 2. Retain the four connectors from S in
each exterior direction and precisely the two required horizontal
edges in each of its four neighboring translates. Keep no other
edges. The graph is square-free: faces containing a base edge lack
that edge, the translated base squares each contain two edges, and
any other face would need a retained edge at exterior weight two.
All blockers specified above are present. Since each A_k is a
matching and each side occurs twice, the deletion cost is 2|X|.
Arbitrarily extending to a maximal square-free graph preserves these
blockers, S and the lower bound on deletion cost. This provides an
obstruction for exchanges whose additions are confined to S, including
when maximality is imposed. It leaves global maximum cardinality open.
