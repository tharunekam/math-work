# Compact geometric case checker

The W40 case matrix checks the 95 original geometric cells selected by the
`only_unit_pairs` cover in `reflection/hybrid.json`. Its other 61 obligations are
reflected pairs refuted by unit propagation. The exact case list, canonical root,
group, row counts and input digests are in `hosted/compact-95.json`.

The `W40 compact grouped geometric cases` workflow runs from
`research/math-fleet/w40`. A push changing the workflow, driver or pin file
starts a verification. The workflow also supports manual dispatch. The common
job compiles the shared formal geometry, ordinal decoder, bit-parallel board,
finite inverse and split rule under Lean 4.33.1, compiler commit
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. It reconstructs each paired CNF
and signed decision tree and compares their SHA-256 digests with the verified
cluster manifest. Its sources and corpus inputs are listed in `compact-inputs.json`.

Each matrix job rechecks the common object and source digests, computes its
propagation schedules, materializes the geometric clauses from compact group
indices, and invokes the Lean kernel. The driver partitions larger decision
trees into subtrees of at most 32 terminal rows and constructs the original
case theorem by Boolean case analysis. A resource failure re-partitions the
affected subtree. Its intermediate receipt records the failing command and exit
code. Numerical and geometric declarations receive separate axiom checks.

The job named after a case publishes its exact Lean sources, propagation schedules
and checker receipts in `w40-compact-<node>` and its compiled Lean objects in
`w40-compact-object-<node>`. The final job checks sources, schedules, component
receipts and declarations for every selected cell. The resulting
`w40-compact-95-index-<commit>` gives each artifact's source and object hashes.

From the run packet's `resume-g2` directory, the following commands reproduce
dependency preparation and one case. Set `LEAN` to the absolute compiler path.

```sh
python3 hosted/compact_cases.py base --lean "$LEAN" --work stage
python3 hosted/compact_cases.py matrix
python3 hosted/compact_cases.py case --lean "$LEAN" --work stage --node n00039 --out result
```

The aggregate command expects the downloaded case artifact directories named
`w40-compact-nNNNNN` under `results` and the common artifact under `stage`.

```sh
python3 hosted/compact_cases.py collect --work stage --out results
```
