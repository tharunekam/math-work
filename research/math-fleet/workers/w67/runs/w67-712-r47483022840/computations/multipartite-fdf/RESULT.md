# Weighted Fon-der-Flaass complements on complete multipartite oriented graphs

Let a finite vertex set carry nonnegative weights summing to one. Vertices are partitioned into blocks. There are no arcs within a block and exactly one directed arc between any two vertices in different blocks. Exclude alternating directed four-cycles whose opposite vertices lie in the same block. For three independent samples, the complement of the Fon-der-Flaass interpretation accepts an ordered triple when each of its three positions is incident to an arc and no position sends arcs to both other positions. Repeated sampled vertices are allowed. Write D for its acceptance probability, s_b for the mass in block b and O_i for the total weight reached by an outgoing arc from i.

The Lean theorem `MultipartiteStability.variance_gap` proves

    5/9 − D ≥ (3/4) Σ_i x_i (O_i − 1/3)².

Equality D = 5/9 holds precisely when every positive block has mass 1/3 and every positive vertex has outgoing mass 1/3. Three blocks of mass 1/3 oriented cyclically attain the bound. These statements allow zero-weight vertices and empty blocks.

The proof counts pairs and ordered triples to obtain

    2 Σ_i x_i O_i = 1 − Σ_b s_b²,
    D = 1 − Σ_b s_b³ − 3 Σ_i x_i O_i².

The remaining polynomial estimate separates the cases with at most one block larger than a third and with two such blocks. In the former case weights of smaller blocks can be packed into thirds using exact two-variable inequalities. In the latter case the directed bipartite graph across the two large blocks admits a topological ordering. The weights that occur earlier in this order contribute a lower bound on outgoing-mass variance. `MultipartiteDeficit` combines both estimates. At equality the variance vanishes. The pair and triple identities then imply Σ_b s_b(s_b−1/3)² = 0.

Razborov proved the underlying complete multipartite density bound in *On the Fon-der-Flaass Interpretation of Extremal Examples for Turán’s (3,4)-problem*, arXiv:1008.4707. This directory records a Lean proof with the displayed quantitative bound and equality criterion. The formal conclusions apply to the stated interpretation and the domination condition of `MultipartiteAdmissible.dominated`. The full extremal problem also allows other tetrahedron-free triple systems.

The source files are in `FleetHelpers/`. Exact commands, source hashes, toolchain versions, exits and exported axiom traces appear in `verification/complete-multipartite-kernel.json`, `verification/multipartite-admissible-kernel.json` and `verification/multipartite-stability-kernel.json`. The last receipt uses the strengthened version of `MultipartiteDeficit`. The four specific nine-colour tensors from the uniform census are checked in `NineFDF.lean` with their own receipt in `verification/four-nine-templates-kernel.json`.

https://arxiv.org/abs/1008.4707
