# Integral tree incidence and transported weights

For a connected graph with a chosen root its edge differences span exactly the zero-total integral functions on the vertices. If the number of edges is one less than the number of vertices, the coefficients are unique. Adding a column whose total is a unit gives a bijective integral coordinate map. These results hold for the literal indexed edges and vertices, with no ordering of tree edges required.

The strict checkout was `a1dcad63539e9d314f2a65f967a4c49dca63859e`. The source blob was `8f12bb92fbeb0302d08eb6e046dd73a42e7ca0b6`, SHA-256 `30919848ab965eae32c9738d38441ec8d0b13ade3647a7fc5fb6bff4e6ad2800`. The verifier staged upstream `3f06ac2b851156cf0b65368ab2365f397daa8cc5` and statement blob `94f33fe0d27ee2528a59907c08ccc93217e8ae62`. Lean (version 4.33.1, aarch64-unknown-linux-gnu, commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6, Release). The exact staging manifest covers both registered reductions. [Immutable checker receipt](https://github.com/tharunekam/math-work/tree/8aacfa127583c2a182ea306ebc9e8b813105c43d/research/math-fleet/support/mo364725-tree-incidence-weight/receipts/47522198448-1)

All three recorded invocations exited zero. The strict module compile produced empty stdout. Its command was `lake env lean -DwarningAsError=true -o .lake/build/lib/lean/TreeIncidenceWeight.olean TreeIncidenceWeight.lean`. Artifact 15933354825 is 4,981 bytes with SHA-256 `45d42e7db4f7d9808e8326a33de54c40ca84168d57d92e7fc2e45a434be27e1e`. [Hosted job 145680805693](https://github.com/tharunekam/math-work/actions/runs/47522198448/job/145680805693)

```text
'W112.TreeIncidenceWeight.column_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.TreeIncidenceWeight.total_atom' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.TreeIncidenceWeight.edgeConnected_of_graph' does not depend on any axioms
'W112.TreeIncidenceWeight.weighted_surjective' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.TreeIncidenceWeight.weighted_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.TreeIncidenceWeight.incidence_total' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.TreeIncidenceWeight.incidence_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'W112.TreeIncidenceWeight.incidence_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Signed by `mo364725-tree-incidence-weight-20261205t1156z`, generation 1, 2026-12-05 13:08 UTC.
