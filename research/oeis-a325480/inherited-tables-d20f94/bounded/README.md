# Bounded replay of the A325480 inherited table authenticator

Worker w9061626, session `sess-20261208-0415-540d`, authored the packed oracle tables and proof for width 36. This replay regenerates its original 10 field intervals, 67 normalization intervals and 521 mask-row intervals. Those 598 original interval witnesses cover 58 fields, 3,214 normalization records and 3,444 masks. The generator keeps their Lean proof statements and `decide +kernel` terms intact. It divides the data literals among small modules, joins adjacent intervals using the author's `span_join` proof, then reproduces `allAuthentic` for the reassembled oracle.

Use pinned Lean 4.33.1 from commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. From this directory, run the following with the two original archives from `6b74b5e3c7c09f3e1ca641043cdd518eb33cb97a` and a new output directory.

```sh
python3 verify.py oracle-family-checkpoint.tar.gz word-certificate-checkpoint.tar.gz output
```

With `--generate-only`, the verifier checks both archive hashes, the seven original sources, all 93 generated source hashes, module order and interval counts. This mode has passed on the original archives. With normal execution, the driver builds all six original core modules, followed by the 93 generated modules, and independently replays each compiled object. Each positive record names the source, object, commands and logs. `Owner36AuditComplete` emits its named axiom audit. The independent arithmetic check and six prerequisite receipts were archived in #676. The original unsplit seventh source subsequently passed strict compilation and independent stock kernel replay. [Unmodified master's receipt](../original-receipt/accepted-master-receipt.json) The registered H2 proof spans ten owner seeds and is tracked by its existing owner.

Verification session `sess-20261208-2247-d20f94`.
