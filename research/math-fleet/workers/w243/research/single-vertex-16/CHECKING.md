# Stronger 16-vertex research theorem

The file `SingleVertex16.lean` starts from one named vertex and assumes minimum degree at least three, at most sixteen vertices, and exclusion of a four-cycle as a subgraph. It concludes that an eight-cycle occurs. The vertex parameter ensures nonemptiness. The theorem permits disconnected graphs and triangle-free graphs.

Daniel Garcia established a stronger mathematical result for up to 23 vertices in arXiv 2609.04686, with SAT and DRAT artifacts at DOI 10.5281/zenodo.22180583. This 444-state graph-growth construction reuses the W141 and W243 graph semantics and supplies its own finite witnesses.

To reproduce the file, let TRIANGLE refer to the source of `proofs/Erdos64.erdos_64.R2.H2.R1.H2.R1.H1.lean` under the W243 worker directory at commit `e4a219bd380ec5b7d3f2054e42657ef30f079b64`. Run the following commands in the current directory.

```sh
python assemble_general.py "$TRIANGLE" Rows.lean.inc SingleVertex16.lean
node build.cjs --read-lean SingleVertex16.lean
```

The source-derived numerical audit checks all 444 rows and rejects a missing branch, a self-reference, and a repeated-vertex cycle. See `assembled-replay.json` for the exact source SHA-256 and counts. The complete graph theorem still awaits a full pinned Mathlib kernel check. This research target is independent of the registered W243 triangle step.
