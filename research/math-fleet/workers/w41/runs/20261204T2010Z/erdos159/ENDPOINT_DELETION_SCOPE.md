# Endpoint deletion and the deterministic exchange-edge inequality

`C4EndpointDeletion.lean` imports `C4GlobalExchange`. It supplies a proof
of the independent-set lower bound rather than taking that bound as an
assumption. None of these helpers requires C4-freeness.

For any finite family `E : Finset (Sym2 V)` covering the edges inside a
finite vertex set `B`, select `e.out.1` from each unordered pair `e`.
Mathlib proves `Sym2.out_fst_mem`, so the selection is one of the two
endpoints. Let `D` be the image of these choices and let `J = B \ D`.
An edge inside `J` would have an endpoint in `D`, a contradiction.
The image bound gives `D.card ≤ E.card`, and covering `B` by `J ∪ D`
gives `B.card ≤ J.card + E.card`. The proof also returns `J ⊆ B`.

The specialization chooses exactly

`E = G.edgeFinset.filter (fun e => e.toFinset ⊆ B)`.

Its cardinality is the actual induced graph edge count, by the pinned
Mathlib theorem `SimpleGraph.card_filter_edgeFinset_toFinset_subset`.
Consequently the returned independent set satisfies

`B.card ≤ J.card + (G.induce (↑B : Set V)).edgeFinset.card`.

For a maximum independent set `I`, assume `B` is disjoint from `I` and
all neighbors of `B` lying in `I` lie in `T ⊆ I`. The proved global
exchange theorem applies to `J ⊆ B` and gives `J.card ≤ T.card`. Combining
the inequalities proves both

`B.card ≤ T.card + (G.induce (↑B : Set V)).edgeFinset.card`

and its equivalent natural-number subtraction form. No independence
of `B` is assumed. The graph's actual adjacency, induced graph, and
unordered edge set are retained throughout.

The exact-edge specializations have `Fintype V`, `DecidableEq V`, and
`DecidableRel G.Adj` instances so their literal `edgeFinset` expressions
elaborate. These are ordinary finite/decidability interfaces; classical
instances can supply the latter two. The underlying endpoint-family
lemma does not require finiteness of the ambient vertex type.

## Pinned API inspection

The implementation was written against source inspected at Mathlib
commit `0df444a360eaa60ab8c11dca51a86af692955474`:

- `Mathlib/Data/Sym/Sym2.lean`: `Sym2.out_fst_mem`, `Sym2.mem_iff`,
  and `Sym2.mem_toFinset`.
- `Mathlib/Combinatorics/SimpleGraph/Finite.lean`: `mem_edgeFinset`
  and `card_filter_edgeFinset_toFinset_subset`.
- `Mathlib/Combinatorics/SimpleGraph/Basic.lean`: `mem_edgeSet`.
- `Mathlib/Data/Finset/Card.lean`: `card_image_le` and `card_union_le`.

`EndpointDeletionAxiomGuard.lean` states every full theorem type and
requests an axiom report for each. No placeholder or custom axiom is
included. Compilation and emitted axiom reports remain root-worker
integration obligations; source inspection is not kernel verification.

This is the deterministic input to the random-anchor calculation. It
does not formalize the expectation step, establish a fixed power gain,
or solve `Erdos159.erdos_159`.
