# Single-star optimization in square-free cubes

The general sign question is open in this audit. The following reductions and finite bounds concern the defect D, the number of empty coordinate squares minus the number with exactly two opposite retained edges. Star optimality means maximizing edge count first and minimizing D second against every square-free replacement of the edges at one vertex.

## An exact dimension reduction

Suppose the retained edges in direction j are exactly one parity class of the transverse cube. This is equivalent to every square containing direction j having exactly one j-edge. Both (n−1)-facets of a star-optimal graph are then star-optimal and their defects sum to the original defect. Every crossing square continues to have exactly one j-edge after arbitrary changes to edges of a facet. It is square-free and contributes zero to defect. Thus any improving single-star move in a facet gives the same improvement in the full cube. A least-dimensional positive counterexample cannot have such a direction.

## A sharp family in every dimension

In dimension m≥2, choose a distinguished direction p. Include every edge in p and include each ordinary edge exactly when its lower endpoint in that direction has even Hamming weight. Call the resulting graph H. Each square in two ordinary directions has two adjacent retained edges. Each square containing p has three. Thus H is square-free and D=0.

At a vertex v, let A be the set of retained ordinary directions and B the set of unretained ordinary directions. Flipping any coordinate other than i changes the selection status of the ordinary direction i. The conflict graph for a star replacement consequently consists of isolated vertices A and one clique B∪{p}. A feasible replacement of maximum size takes all of A and one clique member. With the old star removed, the neighbor along p has degree |B|. Along i∈B the neighbor also has degree |B|, since its retained ordinary directions are precisely B minus i and it has the distinguished edge. The changing neighbor cost therefore ties for all maximum stars. At fixed cardinality, replacing an old incident edge to a neighbor of degree d by an absent edge to a neighbor of degree e changes D by e−(d−1), as follows from the sum of degree binomials. Hence every star is lex-optimal. The full cube contains vertices of degrees 1 and m in this family.

## Two independently positioned copies cannot yield a positive star optimum

Choose any two cube-isometric images H₀,H₁ of H in opposite m-dimensional facets of Q_(m+1). Write S for the sites at which the vertical joining edge is retained, and assume the resulting graph is square-free and single-star lex-optimal. Then D≤0 for every choice of the two isometries and S. The conclusion only requires testing a single exchange of two incident horizontal edges at a time. In particular no enumeration is needed.

For a base edge xy put r=1[xy∈H₀]+1[xy∈H₁] and t=1[x∈S]+1[y∈S]. Its crossing square contributes (r−1)(t−1) to D because a full square is excluded. Both internal facets have zero defect, and each has (m+1)2^(m−2) edges. Summing over the m·2^(m−1) base edges gives

    D = −2^(m−1) + Σ_(x∈S) (d₀(x)+d₁(x)−m).

For either fixed facet, let p be its distinguished direction. If i is ordinary and absent at v, star optimality implies

    1[v⊕p ∈ S] ≤ 1[v⊕i ∈ S],

where v⊕i means flipping coordinate i. Indeed, a violation allows dropping the p-edge at v and adding its i-edge. The facet stays square-free and its own D change is zero by the clique calculation. No new full crossing square is possible since v⊕i is outside S. The displayed crossing formula (or its unsimplified edge sum) gives total defect change −1. This contradicts star optimality.

Equivalently, on a fixed cube parity side, use A, the active ordinary directions, to index the vertices. The two sites in the inequality correspond to A and A minus i, with i active at the first site. This indexing is bijective because the ordinary bits are determined by A and parity, and then the p-bit is determined. Thus S on each parity is closed under deleting any element of A. In particular, for every ordinary coordinate i in this facet,

    Σ_(x∈S) (2·1[i active at x]−1) ≤ 0.

Pair each subset containing i with the subset obtained by deleting i to see the inequality.

For two positioned copies, an ordinary direction shared by both facets has the same activation pattern in both, or the exact complementary pattern. This follows by expressing retention in direction i as parity(x)⊕x_i equal to a fixed bit. Its contribution to d₀+d₁−m is therefore an active-sign term bounded above by zero after summation on S, or identically zero. If the two distinguished directions coincide, their contribution equals 1 at every site. Their common perfect matching permits at most 2^(m−1) members of S, since S is independent in the common retained-edge graph. If the distinguished directions p,q differ, the contribution at each of p,q is the indicator that the corresponding base edge is present in both facets. There are 2^(m−2) common base edges in each direction. S contains at most one endpoint of each. In both cases the sum in the crossing formula is at most 2^(m−1), proving D≤0. The inequality is attained within this family by the canonical H in dimension m+1, sliced perpendicular to one ordinary direction.

For identical facets equality in the bound additionally requires S to be a whole parity class. Indeed equality forces |S|=2^(m−1) and equality in every paired down-set inequality, so on each parity the set must be empty or the whole Boolean lattice. This is a necessary condition only.

## Complete finite translation-period families in Q₆ and Q₇

For each n, impose invariance under translations by a subspace of codimension at most three. The star tests below are unrestricted, including moves that break all translation symmetries.

| Dimension | Rank-three period types | Inclusion-maximal orbit selections | Of those with D>0 | Greatest D at a star optimum |
| --- | ---: | ---: | ---: | ---: |
| 6 | 22 | 463,759 | 4,971 | −16 |
| 7 | 43 | 4,968,123 | 79,219 | −64 |

Both upper bounds are attained. Counts across different period types can count isomorphic graphs more than once. There need not be a star optimum for every period type.

A rank-three linear map to F₂³ is specified by its n columns. Changing the output basis leaves its kernel unchanged, and permuting columns is a cube symmetry. The script periods.py enumerates all spanning multisets up to these two operations, including repeated and zero columns. Invariance with a smaller quotient is covered by refining its kernel to a codimension-three subspace. For a fixed quotient, an edge orbit has one indicator for its direction and the unordered pair of its endpoint syndromes, with equal endpoints allowed. Projecting every coordinate square gives a set of indicators forbidden from being simultaneously retained. If an omitted orbit can be added, even a single edge of that orbit can be added and the graph is not star-optimal. It therefore suffices to enumerate inclusion-maximal orbit selections.

The backtracking code branches on retained versus absent indicators. A forbidden row cannot be entirely retained. Its only undecided member must be absent if all others are retained. Every absent indicator needs a forbidden row in which all its other members are retained. No potentially supporting row forces that indicator retained, and a unique potentially supporting row forces all its other indicators retained when it is absent. These deductions preserve all maximal sets. Distinct branch leaves correspond to distinct assignments. At each leaf the verifier computes D from signed degrees, tests all feasible star subsets at representative centers and compares their neighbor costs. Translation invariance transports these tests to every original center. A leaf whose D is already below a previously attained stable maximum may be skipped. The positive count is measured before this cutoff.

A second program expands every reported maximizing example for every period type admitting a star optimum. It directly counts original cube squares and checks every mask at every original center via the defect of its incident squares, with no use of the degree identity. It checks 15 Q₆ examples and 17 Q₇ examples. None of the enumerations is randomized or uses an external solver.

A second symmetry restriction allows arbitrary permutations of n−2 designated coordinates while holding the other two fixed. Exhausting the 110,680 maximal invariant selections in Q₆ and 1,380,336 in Q₇ gave maximum star-optimal D=0 in each. These are different finite families from the translation families. The programs also cover the two-block coordinate permutations recorded in q6blocks.log and q7blocks.log.

Run from this directory with a C++20 compiler and Python 3.

    g++ -std=c++20 -O3 quotient.cpp -o quotient
    g++ -std=c++20 -O3 coordinate_blocks.cpp -o coordinate_blocks
    for n in 6 7; do python periods.py "$n" 3 | while read -r c; do ./quotient 3 "$c"; done; done
    for p in 6 51 42 33 411 7 61 52 43 511; do ./coordinate_blocks "$p"; done
    python -I -S verify_examples.py

The outcomes restrict two symmetry families and the specified facet construction. They supply neither a full unrestricted Q₆ or Q₇ sign theorem nor a counterexample. The earlier Q₅ solver conclusion retains its original status without a separate proof object.
