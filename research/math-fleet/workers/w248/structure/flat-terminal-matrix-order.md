# An arithmetic obstruction to a flat rank-one terminal comparison

Fix even n>2 and suppose the projective tail U_j is nonempty, all its filled components have rank ≤1, and h_(j+1)=h_j. Let D be the projective diameter and F=L_D. Put

    H = s t s t⁻¹,        o_n = order of H in Q_n.

Then j=D−2, 2o_n divides |F|, and no point of F is fixed by the marking reflection θ(g)=diag(1,−1) g diag(1,−1). In particular a rank-one terminal interval is strictly decreasing throughout its nonempty comparisons whenever |F|<2o_n or F contains a reflection-fixed point. These are extra conclusions for the projective spheres; rank one already gives full signed weak descent.

## The faces must form a cycle

Use the flat-component classification in terminal-signed-rank-one.md. Every component has a connected unicyclic face-adjacency graph. Each unshared rotation pair has one low endpoint in L_j; the unique in-face translation edge there goes to the assigned middle endpoint of a shared rotation pair. Each shared middle is assigned exactly once. In any face with t shared pairs, its 3−t free pairs must therefore be assigned to distinct shared pairs of that same face, so 3−t≤t. The face-adjacency graph has minimum degree two and average degree two, hence every face has exactly two shared pairs. All its far endpoints are at j+2, giving D=j+2.

In each face the three translation edges form a matching of its six endpoints. There are two shared pairs (far/middle) and one unshared pair (low/middle). The three matching edges connect one low to a shared middle, the other shared middle to the far endpoint of the first shared pair, and the other far endpoint to the unshared middle. For a fixed shared pair the middle endpoint sees the low along one incident face, the far along the other. Its far partner consequently has a translation edge to a shared middle along exactly one of the two faces and an edge to an unshared middle along the other. This rules out multiplicity ambiguity in what follows.

## Forced two-letter moves and their arithmetic order

For each z∈F its rotation partner zs is a shared middle. Thus exactly one sign ε(z)∈{+1,−1} satisfies z s t^ε(z)∈F. Exactly one sign δ(z) likewise satisfies z t^δ(z) s∈F, by the matching analysis. These signs are equal. If they were opposite, all three elements of the right orbit z⟨s t^ε(z)⟩ would lie in F, since s t^ε has projective order three. These three points and their three rotation partners form one complete native hexagon (the ε=− case is the translate of the corresponding s-conjugate native face). All three of its rotation pairs would be shared, contrary to degree two.

Define f(z)=z s t^ε(z). At f(z) the reverse path to z has type t^(−ε(z))s. The uniqueness of δ there yields ε(f(z))=−ε(z). Following two steps gives

    f²(z)= z(s t^ε(z) s t^(−ε(z))).

The ε=+ and ε=− right factors are cyclic permutations of each other and have the same order o_n. Every orbit of f has exactly 2o_n points: no odd iterate fixes a point because the sign flips, and the even iterates are precise powers of the indicated right factor. This proves divisibility without an assumption that F is a subgroup. The marking reflection exchanges ε with −ε by uniqueness, so it cannot fix any farthest vertex in a flat configuration.

Up to an integral sign and conjugation by diag(1,−1), H is the positive matrix [[1,1],[1,2]], of determinant one and spectral radius φ². Its order o_n can be obtained by powering this explicit matrix until it is ±I modulo n. The trace of its o_n-th power has magnitude at least n²−2 by the integral principal-congruence trace identity (the positive matrix is hyperbolic). Hence o_n ≥ (log n)/(log φ)−O(1). A flat rank-one step therefore requires at least (2/log φ) log n−O(1) distinct farthest points.

In 310 independently recorded even-level profiles available in the worker corpus at the time of analysis, all terminal cardinalities were strictly smaller than 2o_n. The largest observed ratio was 17/24 at n=144. This finite observation motivates the arithmetic obstruction; it is not a uniform bound on all possible farthest sets.
