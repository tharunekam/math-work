# Replaying the nine-point bound

The proposed theorem says that every nine-point set in the Euclidean plane determines at least three distances attained by at most nine unordered pairs. A triangular-lattice example attains equality. The source for the universal lower bound is `NineThreeRare.lean`. The declaration `Erdos132.NineThreeRare.sharp` in `NineThreeRareSharp.lean` combines the lower bound with the physical example.

The universal proof source is pinned at `908a476f36d48350707fe3ad00f3609901f9da15`. Its complete stock Lean 4.33.1 check is [run 47766279274, job 146452075142](https://github.com/tharunekam/math-work/actions/runs/47766279274/job/146452075142). That job was queued when this note was written. The independent exact finite audit below passed. The physical extremal example passed [run 47714472533, job 146287425248](https://github.com/tharunekam/math-work/actions/runs/47714472533/job/146287425248). The two results have separate receipts.

## Replay the finite audit

In a checkout of this evidence branch run the following from this directory. Node needs no third-party packages. If the catalogue lives elsewhere pass the path to the immutable `models.tsv` as a single argument.

```sh
node audit_complete.mjs
```

The program verifies the SHA-256 of the catalogue, reduction data, main anchor files and every supplementary anchor page before use. It independently reconstructs each five-colour spoke from the induced four-colour chart and its missing-vertex mask. It verifies both the order in which site pairs are encoded and the direction of the palette permutation. It also re-enumerates every admissible last exterior triangle and checks its displayed obstructed pair.

| Independently replayed step | Count |
| --- | ---: |
| Eligible seven-point marked models | 67, forming 66 cases after an explicit symmetry |
| Six-point roots in the two-matching case | 34 |
| Masks tested against the numerical guards | 14,336 |
| Chart occurrences used for reconstruction | 2,049 |
| Projected anchor rows reconstructed | 37,633 |
| Explicit negative witnesses | 1,601 |
| Signed forbidden subpattern embeddings | 998 |
| Two-circle overlap contradictions | 603 |
| Admissible exterior triangles meeting a certified obstruction | 1,928 |

The 1,601 negative witnesses consist of 516 first spokes on seven-point roots, 415 complete partnered words, 316 first spokes on six-point roots, and 354 additional two-spoke charts. Four-colour chart exhaustiveness and the transfer from Euclidean configurations to these integer trials use their own Lean proofs. `independent-final-audit.json` records the audited source digests and counts.

## Replay the physical proof

The workflow `.github/workflows/w50-sharp-nine-final-proof.yml` at the proof pin records all checkouts, commands and imports. It restores the source-attested four-colour foundation from `6e8fa2541f4853486857130c5bc82f5bd4694909`, takes the edge orientation from `9b0f4082b749eab8e2b59e29ab0cdb2521a74843`, and takes the physical witness from `f3acb80091a33f066e2d5a6c50def25cf5cea686`. The Mathlib project is `google-deepmind/formal-conjectures@9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The toolchain is `leanprover/lean4:v4.33.1`.

After preparing the exact checkout directories and `LEAN_PATH` as in the workflow, invoke the stock checker driver from the pinned Mathlib project. Supply the original packet directory, a fresh build directory, the receipt directory and the displayed source checkout paths.

```sh
python "$src/grade_sharp_nine.py" "$packet" "$work" "$receipt" "$edge/ScarceColourCover.lean" "$witness/finite" NineThreeRareSharp
```

The driver rebuilds the generated chart proofs, verifies the six-site source hashes, checks every transitive local import needed by the endpoint, and records each Lean log, source and object digest. The physical argument first reduces a potential counterexample to five distance labels. It then produces either a seven-point chart with one deleted rare colour or two disjoint three-edge matching classes with a six-point anchor. The weighted seven-point spoke analysis rules out the first alternative. In the second, the three exterior vertices must realize an edge-frequency vector of `[10,10,10,3,3]`. The matching certificates force an impossible pair in each of the remaining 1,928 triangles.
