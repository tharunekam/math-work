# Uniform bound for choosing a whole independent batch

Let G be a d-regular triangle-free graph with d≥1. Let L be the maximum codegree of two distinct vertices. For *every* independent set S of size r with rL≤d/2, the degree-sequence Shearer score Φ satisfies

    |r + Φ(G−N[S]) − Φ(G)| = O(r² L log(d+2)/d).

This is uniform even if S is chosen by an adaptive algorithm with full access to the graph. In particular the gain per selection tends to zero for r=o(d/(L log d)). For L=O(log d), the statement covers all r=o(d/log²d). The previously recorded one-vertex calculation was restricted to r=1.

## Exact identity

Use the notation f and δⱼ=f(j−1)−f(j) from Conditioning.md. Let J=N(S) be the union of the open neighborhoods of S, let R=V(G)∖(S∪J), and put h=rd−|J|. For x∈R write cₓ=|N(x)∩J|. Let e(J) count the edges internal to J. Then

    ∑_{x∈R} cₓ = rd(d−1) − d h − 2e(J).

Indeed the degree sum d|J| counts e(J) twice, all rd edges between J and S once, and the edges between J and R once. Also the deleted vertex count is r(d+1)−h. Expand Φ on the surviving vertices and use 1−(d+1)f(d)+d(d−1)δ_d=0. The resulting exact gain is

    h [f(d)−dδ_d] − 2e(J)δ_d
    + ∑_{x∈R} [f(d−cₓ)−f(d)−cₓδ_d].

The first term measures overlapping neighborhoods of selected vertices. The second measures edges between these neighborhoods. The third measures the nonlinearity of the local scores.

## Estimating the contributions

A vertex appearing in a≥1 of the selected neighborhoods contributes a−1 to h and binom(a,2) to the sum of their pairwise intersections. Hence h≤L binom(r,2). Each edge of J connects neighbors of two different selected vertices, because a single neighborhood is independent. For a given unordered pair s,t∈S, the number of edges between N(s) and N(t) is at most dL: for each x∈N(s), its number of neighbors in N(t) is the codegree of x and t. Here x≠t by independence of S. Thus e(J)≤dL binom(r,2). Finally cₓ≤rL since every neighbor counted by cₓ is a common neighbor of x and some s∈S.

The exact identity f(d)−dδ_d=(d+1)f(d)−df(d−1) identifies this coefficient with the monotone scaled increment from RESULTS.md. Its absolute value is at most 2/d. Conditioning.md shows |δ_d|=O(log(d+2)/d²) and |δ_{j−1}−δⱼ|=O(log(j+2)/j³) for j≥2. The first two gain contributions are therefore O(r²L/d) and O(r²L log(d+2)/d). For the last one, every cₓ≤d/2 in the stated range. The second-difference estimate bounds its absolute value by

    O(log(d+2)/d³) ∑ cₓ(cₓ−1)
    ≤ O(log(d+2)/d³) (rL) rd(d−1).

This proves the claimed bound, including the case L=0 where all contributions vanish.

At Ramsey scale, this is an obstruction to earning an order-one gain *per selected vertex* by short-batch conditioning in an initially regular, low-codegree graph. It leaves open other graph families, longer adaptive continuations, estimates using more information than the degree sequence, and the Ramsey limit itself.

## Verification and attribution

Batch.lean gives Lean proofs of the linear cancellation and finite summed remainder, conditional on the boundary count and local curvature bound. The compiler and source hashes are recorded separately in the verification receipt. The combinatorial counts and the asymptotic estimates are given above. The exact computation `python3 batch_audit.py` checks every independent set of the positive-degree regular triangle-free isomorphism types through six vertices, the Petersen graph, the Heawood graph and the four-cube. Its 1,367 selections verify all three combinatorial bounds, the boundary identity, the gain identity and the finite curvature estimate.

The degree score and closed-neighborhood recursion are Shearer's. The publication proves its general independence lower bound and additional estimates for large girth. [Shearer, J. Combin. Theory B 53 (1991)](https://doi.org/10.1016/0095-8956(91)90080-4)

The deterministic zero-rainbow palette case in Rainbow.md also follows from the more general multicolor extremal result of Keevash, Saks, Sudakov and Verstraëte. Their theorem concerns prescribed dense color supports. The independent sparse-overlay calculation in Rainbow.md works with the template edge randomness and the particular coordinate projections. [Keevash et al., Advances in Applied Mathematics 33 (2004), Theorem 1.2](https://doi.org/10.1016/j.aam.2003.08.005)
