# Independent source review of Nikoghosyan’s circumference bound

**Disposition.** I found no outstanding mathematical or source-integrity issue in the reviewed file. I independently read the proof and its dependencies, checked its assembly, ran the pinned structural linter, and checked six finite examples. I did not author or edit proof code. I verified the full checker’s accepted verdict, its root-qualified target guard, and its axiom report against that same digest.

| Item | Reviewed value |
| --- | --- |
| Registered child | `Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1` |
| Lean declaration | `OMA.solution : OMA.R_Arxiv_2606_03696_bondy_conjecture_R1_H1_R1.H1` |
| Source | `official-checker/proofs/Arxiv.2606.03696.bondy_conjecture.R1.H1.R1.H1.lean` |
| SHA-256 | `a4fd3ccec7374083e529798d718192ffecdf39eb575f6239aa8d61b1f6082fb4` |
| Size | 86,808 bytes, 1,944 lines |
| Registered reduction Git blob | `a862bd889da7193315c785b4f04a869597b6c3bc` |

## Statement and proof

I compared the declaration with the reduction’s definition of `H1`, the definition of `offWalk` in the pinned Formal Conjectures source, and Theorem 1 in the local copy of Nikoghosyan’s 2009 paper. For a longest cycle $C$, $p$ is the edge length of a supplied longest path in the subgraph induced on vertices outside $C$. The statement is $|C|\ge(p+2)(\delta-p)$. This child requires neither connectivity nor a lower bound on the minimum degree. It is distinct from its sibling and the parent Bondy conjecture.

1. **Extremal paths.** All vertices of the outside path form distinct roots. The trivial family makes the first maximization feasible. Finite bounds on the number and total length of the legs make both maxima attainable. An uncovered terminal neighbor extends one leg. Truncating to one edge preserves the first maximum and proves that every neighbor of a trivial root lies on a root or first edge. Pairwise disjointness also implies that each leg meets the original path only at its root.
2. **Terminal degrees.** For a nontrivial leg of length $L$, longestness in the induced graph gives $2L\le p$. Each foreign tip contact supplies a simple route long enough to pay for the number of neighbors on that leg. The corridor used to join two spokes excludes the pivot root, allowing the pivot root itself to be a contact. Replacing a spine segment and extending from its two ends gives the forward and wrap inequalities. The weighted sum counts both changes of type even with only two contacts. Separate one-edge, singleton-contact and empty-foreign-contact arguments cover the degenerate cases. Counting the same trivial-root/first-edge adjacencies from each side cancels the correction and bounds the sum of outside terminal degrees by $(p+1)p$.
3. **Cycle incidences.** Distinct terminal indices have an outside path at least their index distance, including either ordering of the indices. Equal indices use the trivial path. Lifting through the induced embedding preserves simplicity, length, and avoidance of $C$. The cycle arguments construct actual simple cycles. For a single marked cycle vertex, the one-terminal case uses the minimum simple cycle length, and the multi-terminal case uses a positive-length return through two distinct terminals. For two or more marks both arcs between distinct marks enter the proof. Empty sums and unions are covered directly. Counting cycle positions uses exactly one representative per vertex, including the common initial and final vertex.
4. **Final inequality.** At each terminal the ambient degree splits into the induced outside degree and the count of neighbors on $C$. If $m=p+1$, the outside sum bound implies that the sum of cycle-neighbor counts is at least $m(\delta-p)$. Since $m>0$ and each individual count is bounded by the union size, that union has size at least $\delta-p$. Adding the two bounds gives the target. Subtraction in the final inequality occurs in the reals. The only cast of the natural subtraction $m-1$ uses $1\le m$, which follows from `Walk.length_support`. The proof therefore covers $p=0$ and $\delta\le p$. When the whole graph lies on $C$, the registered quantifiers supply no outside vertex or path.

## Assembly and trust checks

The initial source with digest prefix `f24a7cec` placed `SpokeGaps` before `SpreadingRoutes`, whose declaration it used. I reported this before the full checker. I verified the corrected digest above and compared all 14 flattened component bodies with their source files after removal of their imports and leading/trailing whitespace. Each component hash matched the manifest, and every local import referred to an earlier component. The duplicate short helper names belong to distinct namespaces.

The only flattened imports are the registered reduction and Mathlib. The file declares the target exactly once, has no target redefinition or reference to an upstream conjecture proof, and uses no axiom declaration, placeholder, native proof shortcut, custom elaborator, compiler option, or hidden Unicode control character. All eight recorded checker, catalog and reduction Git blob IDs matched their local bytes. Running the pinned linter on the exact proof path returned `ok: true`, the expected theorem, target and prerequisite, and an empty error list. The full checker returned exit code 0. Its root-qualified guard checked the exact registered H1 against the root-qualified solution. Its post-marker axiom report listed exactly propext, Classical.choice, and Quot.sound. Five nonblocking Lean style warnings concern unused section variables or the choice between simp and simpa.

## Independent nonvacuity checks

I enumerated simple cycles and, for every distinct longest-cycle support of each graph, simple paths on its complement. The table reports the common outcome for all such supports, with $p$ in edges. A mark here means a cycle vertex adjacent to the complement. In these examples every outside vertex is a trivial spreading terminal for the indicated longest path, or has no cycle neighbors.

| Graph | $\delta$ | $p$ | Distinct longest-cycle supports | Marks | $(p+2)(\delta-p)$ | Cycle length |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Complete bipartite $K_{2,3}$ | 2 | 0 | 3 | 2 | 4 | 4 |
| $K_2$ joined to three disjoint edges | 3 | 1 | 3 | 2 | 6 | 6 |
| $C_5$ disjoint from the three-vertex path | 1 | 2 | 1 | 0 | −4 | 5 |
| $C_4$ disjoint from one edge | 1 | 1 | 1 | 0 | 0 | 4 |
| $C_4$ with a pendant vertex | 1 | 0 | 1 | 1 | 2 | 4 |
| $C_6$ and a triangle sharing one vertex | 2 | 1 | 1 | 1 | 3 | 6 |

The last graph has two distinct outside terminals sharing a single marked vertex. The first two graphs attain equality for positive minimum degree. These finite checks supplement the general source argument.
