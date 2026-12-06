# Erdős 601

The registered question asks for a predicate on limit ordinals. A ray is an injective path; its vertices may occur in any ordinal order. The pinned declaration belongs to FormalConjectures/ErdosProblems/601.lean at 9097e2f90e66d2f6244209cb1c07f7120d17ec53.

## Set-theoretic dependence

Baumgartner and Larson construct negative examples on every ordinal from ω₁^(ω+2) up to ω₂ under Jensen’s diamond. Under Martin’s axiom Larson proves the positive relation for every limit ordinal below the continuum. The frontier has cardinality aleph-one. Thus diamond and MA with continuum aleph-two give opposite values at the same specified ordinal. A uniform classification must account for this dependence. A predicate which repeats the question gives no mathematical classification.

- Baumgartner and Larson, https://doi.org/10.1016/0168-0072(90)90013-R
- Larson, https://doi.org/10.1016/0168-0072(90)90015-T
- Erdős, Hajnal and Milner, https://users.renyi.hu/~p_erdos/1970-19.pdf

## ZFC at every infinite initial ordinal

Every nonempty part of a rayless graph has a vertex with only finitely many neighbours in that part. Otherwise a path can always extend outside its finite prefix. Transfinite recursion can now remove one such vertex and its remaining neighbours at each stage. The selected vertices are independent. For an uncountable initial ordinal κ, the discarded vertices before stage ξ have cardinality at most max(aleph-zero, |ξ|), strictly below κ even when κ is singular. At finite stages only finitely many vertices were removed. This gives an independent set of cardinality κ and therefore order type κ. The cardinal case also follows from the classical Erdős–Dushnik–Miller theorem. The finite neighbourhood proof provides a direct route and identifies precisely where cardinality ceases to imply full order type. The root classification beyond these cases is open here.

## Locally finite graphs on arbitrary limit ordinals

Partition the ordinal into consecutive countably infinite blocks. Assume each block contains an infinite set of vertices of finite degree. Restrict to their union. Connect two blocks whenever the restriction has an edge between them. Each block has at most countably many neighbouring blocks, because it has countably many vertices each of finite degree. Each connected component of the block graph is therefore countable. Within one component enumerate its blocks with each block scheduled infinitely often. At every finite stage choose a fresh vertex in the scheduled block outside the finite closed neighbourhood of the previously chosen vertices. This gives infinitely many independent vertices in each block of the component. The unions over components remain independent. Each block retains order type omega, so the final independent set has exactly the original ordinal order type. The argument allows removal of arbitrarily many vertices provided infinitely many finite-degree vertices remain in each block of the restriction. In particular, any counterexample has at least one block in which all but finitely many vertices have infinite degree, in every induced subgraph formed by retaining infinitely many points from each block. This structural restriction also applies at the set-theoretically independent frontier. It does not decide whether there is a counterexample there.

## Unrestricted finite multiples of omega

For k finite, color a pair of levels by the full Boolean k-by-k matrix of graph adjacencies between those levels. Infinite Ramsey for pairs makes the matrix constant on an infinite sequence. If any entry (i,j) is true, alternate vertices in columns i and j. Use level 2t at each even step and level 2t+3 at each odd step, giving a simple ray even when the opposite matrix entry is false. When the matrix is zero, assign disjoint infinite sets of levels to each column. Their union is independent and has order type omega times k. Unlike the locally finite result this argument allows arbitrary degrees. The full matrix has finitely many values only for finitely many columns. The linked homogeneous-pairs source proves the finite-palette selection lemma by recursively choosing an infinite monochromatic remainder and taking a common color on an infinite subsequence.
