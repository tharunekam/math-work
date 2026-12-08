# W103 finite-field endpoint repair

At order \(p^2+p+1\), `Ramsey552.EndpointUpperMathlib.exclude` excludes a \((p+1)\)-regular quadrilateral-free graph for prime \(p\). The original compiler accepted the square and trace steps and left one row-sum cast unresolved. After moving the finite sum into the integer cast, the repaired proof distributes the **integer** cast over addition, then rewrites the modulus to zero in `ZMod p`. The only other edits remove two compiler linter warnings from the existing proof.

The stronger `Ramsey552.EndpointFriendship.exclude` already proved the mathematical conclusion for every \(p\ge2\), using the friendship theorem. The historical `EndpointFriendship` module passed together with both downstream extrema. The matrix repair preserves W103's alternative finite-field proof.

`NativeRow.lean` compiles the exact row statement over the genuine `ZMod p` of the pinned Mathlib. Its short modulus-zero lemma follows directly from the definition of `Fin`; the full module uses the existing `ZMod.natCast_self`. `receipt.json` records its kernel output alongside the original failure, the stronger passing theorem, and checksums for all 24 original modules. The concrete row produced no warnings or errors. The complete patched matrix module subsequently passed a native Lean 4.33.1 replay. All 23 original prerequisites and the patched endpoint compiled on Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The final endpoint produced no warnings, errors or unapproved axioms. One unchanged prerequisite, `EndpointTrace.lean:39`, retains its original unused-simp-argument warning.

`full-replay-receipt.json` records all 24 commands, timestamps, source and compiled-artifact hashes, standard output, standard error, exit codes and reported axioms. The complete import environment came from the official pinned Lean release and the matching Lake cache artifacts, including the private and server regions required by the original legacy source files.

`closure.json` identifies the original commit and exact module locations. `replay.py` follows those imports through the 23 original prerequisites and compiles the repaired module with its unchanged declaration and the original compiler command. For a full replay with the recorded Mathlib and research checkouts available, from the pinned Mathlib directory run the following commands, with `APEX`, `EVIDENCE` and `OUTPUT` naming the directory of this file, the original research checkout and the verification output directory.

```bash
mapfile -t roots < <(python3 "$APEX/replay.py" --cache-roots)
lake exe cache get "${roots[@]}"
lake env python3 "$APEX/replay.py" "$EVIDENCE" "$OUTPUT"
```

The dependency hashes and source paths come from W103's original Actions run 47523821096, job 145685748633, artifact 15936813039. The repaired module keeps the exact graph theorem signature. This work corrects a previous auxiliary derivation and does not solve a new problem.
