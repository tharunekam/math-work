# Two local obstructions in a triangle-free Ramsey graph

## Deleting vertices to obtain a smaller template

Let G be triangle-free of order N with maximum degree Δ. Delete D and let U=V(G)∖D. Suppose a homomorphism from G[U] into a loopless triangle-free graph has m nonempty fibres. For each nonadjacent u,v in G, let λ(u,v) be the largest number of internally vertex-disjoint length-three paths between them in G. For *any* set M of disjoint pairs of surviving vertices, each pair in a common fibre, one has

    ∑_{(u,v)∈M} λ(u,v) ≤ e(D,U) ≤ Δ |D|.

For each pair select a maximum packing of paths u–x–y–v. Every path meets D internally, since otherwise identifying its ends would give a triangle in the image. Choose a deleted internal vertex per path. Distinct paths for a fixed pair choose distinct vertices. For a fixed deleted vertex x, each pair that charges x has a surviving endpoint adjacent to x. Since the pairs have disjoint endpoints, this gives distinct boundary edges at x. Summing over x proves the bound.

Computing λ reduces to bipartite matching between the exclusive neighborhoods N(u)∖N(v) and N(v)∖N(u), with edges inherited from G. A common neighbor cannot be part of such a path by triangle-freeness. Distinct matched edges correspond to internally vertex-disjoint paths.

Let η>0 and Δ>0. Make a graph of the nonadjacent pairs for which λ(u,v)<ηΔ, and suppose its matching number is at most b. Pair within each fibre to obtain |M|≥(|U|−m)/2. At most b pairs in M have λ<ηΔ. Therefore

    m ≥ N − |D| − 2b − (2/η)|D|.

If b and |D| are both o(N), every triangle-free image retains N−o(N) vertices. This quantifies the obstruction to compressing a near-extremal graph after deleting exceptional vertices. Proving or refuting this path-packing condition for an extremal family is a separate mathematical question. In finite examples, the Petersen graph has λ=2 for every nonedge and Δ=3. In K₃,₃ every nonedge has λ=0.

The fractional-coloring argument of RESULTS.md also applies after deletion. If N∼c k²/log k, α(G)<k and |D|/N→δ<1, then m≥((1−δ)²c−o(1))N. The packing inequality gives information through explicit length-three paths, even without knowing α(G).

## Choosing a vertex in a regular graph

Let G be a d-regular triangle-free graph, d≥1. Write Φ(G)=∑ᵥ f(d(v)) for the [1991 Shearer score](https://doi.org/10.1016/0095-8956(91)90080-4). The function f has f(0)=1 and f(d)=[1+d(d−1)f(d−1)]/(d²+1). Upon selecting v into an independent set, remove its closed neighborhood. Put R=V(G)∖N[v], cₓ=|N(x)∩N(v)| for x∈R and δⱼ=f(j−1)−f(j). One has the exact identity

    1 + Φ(G[R]) − Φ(G) = ∑_{x∈R} [f(d−cₓ)−f(d)−cₓ δ_d].

Indeed, ∑cₓ=d(d−1), since triangle-freeness puts every other endpoint of a nonreturning two-edge walk from v in R. Every x∈R loses cₓ neighbors. The recurrence for f gives 1−(d+1)f(d)+d(d−1)δ_d=0. These three equalities give the displayed formula.

Every cₓ in {0,1} contributes zero. Thus for any d-regular graph of girth at least five, choosing any single vertex gives exactly its previous Shearer lower bound. The Petersen graph is an example. On the cubic Möbius ladder the gain is 2/25 at every vertex, whereas on K₃,₃ it is 24/25.

There is also a uniform asymptotic estimate in terms of local four-cycles. If L=max cₓ≤d/2, let C₄(v) count unoriented cycles of length four through v. Then

    |1 + Φ(G[R]) − Φ(G)| = O(C₄(v) log(d+2)/d³) = O(L log(d+2)/d).

To see this, let h(j)=j f(j−1), j≥1. The increment formula in RESULTS.md and nonnegativity of f yield h(j+1)−h(j)≤(j+1)/(j²+1)≤2/j, so f(j)=O(log(j+2)/(j+1)). The recurrence also gives

    δⱼ = [(j+1)f(j−1)−1]/(j²+1) = O(log(j+2)/j²).

For j≥2, the difference of the numerators at j−1 and j is jδ_{j−1}−f(j−1)=O(log(j+2)/j). The reciprocal denominators differ by O(1/j³). Consequently |δ_{j−1}−δⱼ|=O(log(j+2)/j³). In each term in the gain identity, telescope f(d−c)−f(d) as ∑_{a=0}^{c−1}δ_{d−a}. Since d−c≥d/2, the difference from cδ_d has absolute value O(c(c−1)log(d+2)/d³). Finally ∑ cₓ(cₓ−1)=2C₄(v) and ∑ cₓ(cₓ−1)≤(L−1)d(d−1) when L≥1. The case L=0 has exact zero gain.

In particular, even choosing the highest-gain first vertex yields an additive o(1) when every pair has codegree O(log d) and d→∞. Iterated degree changes and the independent-set contribution of additional rounds require separate control. The estimate only concerns this single conditioning step at a regular starting graph.

## Reproduction

Use Lean 4.33.1 with the pinned Mathlib installation. Compile Structural.lean first to make its olean available, then run Lean on Conditioning.lean. The latter checks the algebraic gain cancellation, the centered finite sum assuming its two-edge count, the homomorphism obstruction on an individual path, and the final double-counting inequality given row and column bounds. The graph-counting reductions and analytic estimate above are written proofs.

Run `python3 condition_audit.py` alongside `audit.py`. It enumerates all 66 triangle-free isomorphism types through six vertices, 3,027 deletion sets and 36,590 partitions, checking the strongest packing bound for every one of the 16,361 triangle-free quotients. It verifies 33 regular vertex selections and separately computes the Petersen, Möbius-ladder and complete bipartite examples. All score computations use exact rational arithmetic.
