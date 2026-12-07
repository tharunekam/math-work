# A rank bound for diagonal Ramsey graphs over every field

Let k ≥ 3 and let G be an N-vertex graph containing neither a clique nor an independent set of size k. A fitting matrix has entry 1 on each edge and 0 on each nonedge, with arbitrary diagonal, over a single field F. Write r for its rank. The field can depend on k or on G.

For an integer t ≥ 3, put D = ceil(log₂ t), K = (k−1)(R(k,t)−1), and

    H(s) = 2^[floor(s/2) + floor(s/(2D−2))].

Then

    N ≤ r²+r + K[H(r)+H(r+1)].

For the ordinary adjacency matrix alone the sharper bound is N ≤ K H(r). In the two Ramsey numbers here, R(k,t) forces a k-clique or a t-element independent set, and R(k,k) denotes the diagonal threshold. The finite theorem does not require G to have critical order.

## The rank drop in an induced graph

Consider an induced subgraph with ordinary symmetric zero-diagonal adjacency matrix A over F, and write s = rank A. Give the coordinate space F^V its symmetric bilinear form with matrix A. Quotient by its radical to obtain a nondegenerate space W of dimension s. The images x_v of the coordinate vectors satisfy B(x_u,x_v)=A_uv. Coordinate images span W. This construction includes characteristic two.

Partition vertices by equality of their entire current adjacency rows. Vertices in one class are independent, as can be seen at the coordinate indexed by either vertex. A class thus has at most k−1 vertices. If there are fewer than R(k,t) distinct rows the node has at most K vertices.

Otherwise choose one representative per row class and apply the definition of R(k,t). The inherited graph has no k-clique, so it has t pairwise nonadjacent representatives with pairwise distinct rows. Let U be the span of their coordinate images, of dimension d. It is totally isotropic because every entry of their principal block is zero. The map W → F^V sending x to its pairings with every coordinate image is injective. The d-dimensional row space corresponding to U therefore has some d columns on which evaluation is injective. Its t selected distinct binary rows give distinct binary words on those columns. Hence t ≤ 2^d, or d ≥ D.

Select d of the independent representatives whose images are a basis of U. Partition the whole node by the d ordinary adjacency bits to this basis. There are at most 2^d cells. On a fixed nonempty cell every vertex induces the same functional λ on U. Its kernel L is totally isotropic and has dimension at least d−1. Every vertex image of the cell belongs to L-perpendicular. Thus its principal adjacency matrix is represented by the induced form on L-perpendicular / L. This quotient has dimension s−2 dim L, by nondegeneracy of W. The cell's ordinary adjacency rank is at most s−2d+2. For the all-zero pattern it is at most s−2d. No vertices or diagonal entries are modified when a cell becomes a new node.

Induct on s. At an internal node d ≥ D ≥ 2 and the children have strictly smaller rank. The first floor in log₂ H drops by d−1 on replacing s by s−2d+2, and the second drops by at least one because d−1 ≥ D−1. Consequently 2^d H(s−2d+2) ≤ H(s). The terminal bound K and the sum over cells prove the claimed ordinary-adjacency estimate, including multiplicities.

## Arbitrary diagonal

The entrywise square M∘M has rank at most r². Indeed, expand M as a sum of r outer products and multiply the two expansions entrywise. The matrix M∘M−M is diagonal. Each vertex whose fitted diagonal differs from both 0 and 1 contributes a nonzero diagonal entry, so there are at most r²+r such vertices. On the zero-diagonal vertices use the ordinary adjacency estimate. On the one-diagonal vertices the all-ones matrix minus the restricted fit is ordinary adjacency of the complement, of rank at most r+1. Both induced graphs avoid k in both colors. This proves the finite formula over arbitrary fields, without an assumption on their size.

## Consequence for the Erdős 77 sequence

Set t = max(3,floor(sqrt(k))). The Erdős–Szekeres binomial bound gives log₂ R(k,t) = O(sqrt(k) log k) = o(k), and D tends to infinity. The displayed bounds therefore imply

    log₂ N ≤ r/2 + o(k)

uniformly for fits of rank r = O(k). In particular, take any sequence of graphs with N = R(k,k)−1 and any fitting fields, which may vary. Along every subsequence on which r/k tends to a finite value ρ, the diagonal Ramsey growth along that subsequence has limsup at most 2^(ρ/2). Erdős's probabilistic lower bound gives liminf R(k,k)^(1/k) ≥ sqrt(2). If r ≤ k+o(k) on an infinite sequence, the actual Ramsey roots on that sequence therefore converge to sqrt(2), and the full sequence has liminf sqrt(2). If instead the full liminf is L > sqrt(2), every choice of critical graph and fitting field obeys liminf r/k ≥ 2 log₂ L > 1. These are implications about the actual growth constant. They leave the existence of the unrestricted limit open.

In particular this replaces the larger conditional characteristic-three threshold from the [saturated trace argument](https://github.com/tharunekam/math-work/pull/498). The current theorem needs neither a saturating clique nor an arithmetic progression of primes. The earlier exceptional-characteristic result separately supplies unconditional exclusions of exact equality in those characteristics.

## Related results

Kotlov and Lovász proved the stronger unconditional O(2^(r/2)) bound on the number of distinct adjacency rows over the reals, with a matching family. Ghorbani subsequently reported the exact maximal order of a reduced graph over the reals. Those results apply to characteristic-zero ordinary adjacency, and give a stronger conclusion in that setting. Godsil and Royle's coloring bound for graphs of binary adjacency rank 2m gives (k−1)(2^m+1) for a diagonal k-avoider in characteristic two. The field-uniform recursion above also handles the remaining odd positive characteristics. For each fixed odd characteristic, the independent [approximate-duality argument](https://github.com/tharunekam/math-work/pull/498) gives the stronger Ω_p(k log k) bound on critical graphs. Sudakov and Tomon's real-rank monochromatic-rectangle theorem likewise gives a quadratic real-rank obstruction through a bounded-depth cograph argument. [Sudakov and Tomon](https://doi.org/10.1007/s10107-024-02117-9). The definition of a fitting matrix here fixes every off-diagonal entry, including its value on edges.

- A. Kotlov and L. Lovász, *The rank and size of graphs*, J. Graph Theory 23 (1996), 185–189. DOI 10.1002/(SICI)1097-0118(199610)23:2<185::AID-JGT9>3.0.CO;2-P.
- E. Ghorbani, *Rank and Order of Graphs: A Seidel Matrix Approach*, [arXiv:2611.38892](https://arxiv.org/abs/2611.38892).
- C. Godsil and G. Royle, *Chromatic Number and the 2-Rank of a Graph*, [DOI 10.1006/jctb.2000.2003](https://doi.org/10.1006/jctb.2000.2003).
- Erdős's first-moment lower bound and the open limiting-value question are recorded in the [optimization problems catalogue](https://teorth.github.io/optimizationproblems/constants/17a.html).

## Reproducibility

`audit.js` performs finite-field row reduction on all 1,024 labelled five-vertex graphs over each of F₂, F₃, F₅ and F₇. It checks every nonempty independent set and all its pattern cells, for 109,824 cell-rank tests. For the four fields it also checks every fitted diagonal on each labelled three-vertex graph, totaling 4,024 matrices. The arithmetic recurrence passes 44,919 exact dimension comparisons. The checked-in `audit.json` is the complete expected stdout, regenerated by the PR workflow.

`RamseyIsotropicRank.lean` contains the orthogonal rank budget, its actual Gram-matrix restriction, the constant-pattern kernel that yields the loss 2d−2, the exponent inequality and the integer recursive capacity theorem. `RamseyMatrixGram.lean` realizes an arbitrary symmetric matrix in its radical quotient and derives the concrete inequality rank(A[T,T])+2 rank(A[S,:])≤rank(A)+2. It assumes only that A[S,S] is zero and each selected row is constant across T. `RamseyBinaryProbes.lean` gives actual determining columns of a rectangular matrix, bounds both the distinct rows and the distinct column patterns of a binary matrix, and combines those facts with the cell rank drop for one finite isotropic partition. The Lean 4.33.1 job checks seventeen named declarations across five modules, including the modular determinant estimates and the exterior-pivot completion below. The full extremal iteration, the diagonal case split, and the asymptotic conclusion are supplied as paper proofs.

The [pointwise bound](pointwise-rank.md) gives r ≥ 2 log₂(R(k,k)−1) − 10k/log₂ k for every k ≥ 2²⁴. Its [integer verifier](dyadic_guards.js) checks all eight constant guards and 4,073 dyadic indices against [the recorded output](dyadic-guards.json). The same note gives quantitative error counts for approximate matrices, including asymmetric matrices.

The [simultaneous characteristic bound](characteristic-budget.md) gives one integral off-diagonal minor whose determinant controls all fitting fields at once. For a fixed exponential-order Ramsey graph, the product of all primes admitting a rank at most u fit is at most (√e/2+o(1))√(u ln u) when u=O(k) tends to infinity. The [matrix verifier](determinant_audit.js) tests all 66,551 inputs with [exact expected output](determinant-audit.json).

At the classical first-moment scale there are also [vertex-maximal Ramsey avoiders of large rank over every field](maximal-rank-barrier.md), by the Nguyen–Wood integral-surjectivity theorem. This separates the order-maximum hypothesis from one-vertex maximality.
