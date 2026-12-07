# All maximal six-landmark graphs have a threshold ordering on the three internal classes

Use the nine classes and their physical positive masses t_i and x_i=t_i+1/3−s from C6-boundary-half.md. Assume all normalized degrees are at least 1/3. In statements identifying all strict cross edges, assume the physical graph is maximal triangle-free. The threshold-order theorem below concerns a maximal graph with the stated six landmarks. The monotonicity inequality itself needs only the degree and triangle assumptions.

For u in X_i define the real number

    P(u) = t_i + mass(N(u) ∩ X_{i+1}).

Every edge u→v from X_i to X_{i+1}, oriented cyclically, satisfies P(u)≥P(v). Indeed, the two neighborhoods in X_{i+2} are disjoint. The degree requirement gives

    1/3 ≤ 2t_i + mass(N(u)∩X_{i+1}) + x_{i+2} − mass(N(v)∩X_{i+2}).

The identity x_{i+2}−1/3+2t_i=t_i−t_{i+1} proves the assertion. On an equal-level edge all the inequalities used here are equalities. Thus u sees every vertex of A_i and of B_i, its total degree is exactly 1/3, and the two endpoint neighborhoods partition X_{i+2}. These claims allow arbitrary unequal t_i and do not require pair matchings.

In a maximal graph the converse holds for a strict drop: if P(u)>P(v), any common neighbor of u,v would have to lie in X_{i+2} and would give an oriented path v→w→u contradicting the monotonicity. Nonadjacent vertices of a maximal triangle-free graph have a common neighbor, forcing u,v adjacent. This determines every interlevel pair.

## Every level has an explicit cyclic model

Fix a level z and let l_i be its mass in X_i, and L_i the X_i mass at smaller levels. Whenever l_i>0, the mass of same-level forward neighbors of any vertex in its phase is the fixed value c_i=z−t_i−L_{i+1}. Define c_i=0 for an empty phase. If all three forward pairs have some edge, every l_i and c_i is positive. Applying the partition rule on any same-level outgoing edge shows that the within-level backward degree of each vertex of phase i is l_{i−1}−c_{i+1}. Double count the pair from phase i−1 to phase i to obtain

    l_{i−1} c_{i−1} = l_i (l_{i−1}−c_{i+1}).

Thus for p_j=c_j/l_{j+1}, p_{i−1}+p_{i+1}=1. Each p_j is therefore 1/2. The elementary half-neighborhood rectangle proof in C6-normalized-pair-matchings.md now identifies this level as a blow-up of C6. Its two opposite sites of phase i each have mass l_i/2. If some forward pair has no edge, the three phases form a subgraph of a path. Map each occupied phase into one position of C6 so the two surviving phase pairs are edges of the cycle. The opposite pair of any phase i can be labeled i and i+3 throughout. These embeddings are compatible between different levels because the interlevel relation depends only on the two phases.

Consequently the X core of every such maximal graph admits a weight-preserving homomorphism to an ordered sequence of six-cycles with arbitrary individual site masses. If each phase has at least one equal-level outgoing edge somewhere, its source is adjacent to all of A_i,B_i, forcing A_i–B_i empty. This happens whenever a single level contains all three forward pairs. If those three outer diagonals are absent for any reason, add the A/B outer six-cycle as the last column, with labels i+1,i+4 for A_i,B_i, as in the matching proof. Even partially present vertical pairs then map correctly.

A separate way to force absence of an outer diagonal is x_i>2t_i. Each vertex in A_i or B_i needs mass at least x_i among the opposite local class and X_i (its other possible mass is s−t_i). If a∈A_i and b∈B_i are adjacent, their X_i neighborhoods are disjoint and their two remaining local degrees contribute at most 2t_i in total. Thus 2x_i≤x_i+2t_i. This applies, for example, to all three diagonals when t_i=t<1/12.

## Full image gives equal column profiles

The host with k columns is the circulant on Z/(6k) with differences ±k,…,±(2k−1). Equivalently use site j=ak+r at residue r in {0,…,k−1}, with cyclic site label a mod 6. For r<s the higher-column neighbor labels are a+1,a+4; within a column they are a±1. On a fully occupied image with weight vector w, its host degrees are all at least 1/3 by the physical pullback (allowing extra host edges). Every vertex sees precisely two sites of each fixed column. Summing the six weighted degrees at that column yields 2, so each degree equals 1/3.

The roots of the host adjacency symbol on the 6k-th roots of unity are exactly the nontrivial k-th roots of unity. Indeed at z≠1 the symbol is

    (1−z^k)/(1−z) · (z^k+z^{−2k+1}).

If its second factor vanishes, z^{3k−1}=−1 and z^{3k}=±1, giving z=±1. The only possibility is −1 with k even, and that is already a k-th root. At 1 the symbol is positive. The elementary Fourier basis of the circulant therefore shows that w minus the full uniform vector is k-periodic with zero mean. Hence the six weights of each column are identical, and the strict (5−sqrt(13))/72 ordered-column bound of endpoint/Cyclic-equality-family.md applies. A proper image can instead be analyzed using a missing-site homomorphism when independently available. When one or more outer diagonals persist this paragraph applies only to the core model.

## Using both orientations isolates every vertex that misses a vertical neighbor

Set P⁺(u)=t_i+deg_{X_{i+1}}(u), P⁻(u)=t_i+deg_{X_{i−1}}(u) and T(u)=(P⁺(u)−P⁻(u))/2. The width P⁺(u)+P⁻(u)−1/3 is nonnegative. It is the sum of the excess actual degree over 1/3 and the mass of missing vertical neighbors in A_i∪B_i. The monotonicity proof applies independently in both cyclic orientations. Thus P⁺ and −P⁻ both decrease weakly on each oriented edge, and all strict descending T-pairs in consecutive phases are edges by the same maximality argument. On an equal-T edge, equality holds in both monotonicity inequalities, forcing vertical completeness, actual degree 1/3, and zero width at BOTH endpoints.

If a positive-width vertex u shares its T-level with a vertex in another phase, they cannot be adjacent. Any common neighbor of these two vertices would lie in the third phase at that same T level and form an equal-level edge at u, again impossible. Maximality thus implies that this entire level is phase-pure. A diagonal A_i–B_i edge forces every X_i vertex to miss at least one of its endpoints. Hence all X_i vertices in an affected phase belong to phase-pure levels of this same linear order.

Finally, a selector on the outer-diagonal-free circular model may still give a valid bound in the presence of actual diagonal edges. Let a,b,y be its selected masses in A_i,B_i,X_i. Triangle-freeness of the local triple bounds the original unordered diagonal contribution by

    e_AB ≤ (b/y)(a y−e_AX)+(a/y)(b y−e_BX)  (y>0).

This follows by sampling independently from the three selected distributions: an edge of the A_i–B_i pair forces at least one of the two edges to X_i absent. In particular when y≥max(a,b) the actual diagonal energy is covered by missing vertical energy relative to the circular model. If either a or b vanishes, the actual diagonal contributes zero regardless of y.
