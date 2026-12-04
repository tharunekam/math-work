# Arbitrary extension patterns

`ExtensionPatterns.lean` imports only the frozen `Support` module and proves
the graph part of the one-vertex saturation count. It makes no assertion
about the existence or value of the Erdős 77 limit.

## Interface

Namespace: `Erdos77Extension`.

`extension G A` has vertex type `Option V`. It preserves every old edge
between `some v` and `some w`, and its new vertex `none` is adjacent exactly
to the vertices of the finite set `A`.

The source proves:

- `extension_isNClique_iff`: if `G` has no `(n+1)`-clique, every such clique
  in the extension is obtained uniquely at the set level by adjoining
  `none` to an old `n`-clique contained in `A`.
- `extension_cliqueFree_iff`: the extension avoids `(n+1)`-cliques exactly
  when `A` contains no old `n`-clique.
- `compl_extension`: the complementary graph is `extension Gᶜ Aᶜ`.
- `patterns_cover_of_no_extension`: when both old colors avoid `(n+1)`-
  cliques and no choice of `A` extends them successfully, every assignment
  `A` contains a red `n`-clique or is disjoint from a blue `n`-clique.
- `patterns_cover_of_no_larger_graph`: the same conclusion follows from
  the universal Ramsey property for all graphs on `Option V`.

The last two conclusions are exactly

```lean
(∃ S ∈ Erdos77Deletion.cliquesIn G Finset.univ n, S ⊆ A) ∨
  (∃ T ∈ Erdos77Deletion.cliquesIn Gᶜ Finset.univ n, Disjoint T A)
```

The local theorem quantifies over extensions of the specified old graph.
The universal wrapper quantifies over every graph at the next order. These
hypotheses are deliberately separate: a locally saturated graph can have
fewer vertices than an exact Ramsey-critical graph.

No clique-counting lemma is duplicated here. The covering conclusion is
the input for the separately developed finite uniform-family bound.

## Verification

The complete source passed an independent warm development check and a
fresh direct Lean process. The fresh check used:

```text
python research/erdos77/check_helper.py research/erdos77/ExtensionPatterns.lean --search-path research/erdos77/build-certificate --timeout 1200
```

The receipt records the exact underlying Lean command, search path,
toolchain version, repository commits, source hash, log hash, and imported
Support source/olean hashes. The check exited zero with no warnings or
errors; all five axiom audits contain only `propext`, `Classical.choice`,
and `Quot.sound`. A source scan found no `sorry`, `admit`, custom `axiom`,
or `native_decide` tokens.

- Lean: 4.33.1, commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.
- Formal Conjectures: `9097e2f90e66d2f6244209cb1c07f7120d17ec53`.
- Mathlib: `0df444a360eaa60ab8c11dca51a86af692955474`.
- Source SHA-256: `75f3466399c52d0110dd66e2b25474edaf24d980b95419891d1f5dc7863783fc`.

The immutable source, complete log, fresh receipt, and preceding warm
receipt are in `checkpoints/extension_patterns_m1/`. This is acceptance of
the finite helper module, not the official checker receipt for a completed
`Erdos77.erdos_77` submission.
