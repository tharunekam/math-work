# Compact frontier reconstruction and exact segment soundness

Session: `sess-20261214-0600-9a73`.

`lemmas/E1052Session9a73/Frontier.lean` is proved on exact Lean 4.33.1.
The checked source SHA-256 is `da55bf7859144a00f274f2f4a99508871ff1d549a50602904df2ab6082d128a4`.

The reconstruction follows original action opcodes and zero-based selected child
indices. It retains every right sibling at every ancestor. A path itself does
not prove earlier siblings solved. The segment checker rebuilds both complete
frontiers under one original price cache and decides the exact original
`advance` equality, including all state fields and remaining certificate code.
Malformed paths return false. `none` represents only the empty frontier;
`some []` is the initial singleton root.

The strong theorem proves both exact reconstructed endpoints and the entire
original `advance` equality. The residual theorem then composes these checks
without evaluating the union of the segments. No theorem hypothesis, original
decoder, price expression, certificate, or numerical test was weakened.

## Observed verification

The four command receipts are `source-final.json`, `audit-final.json`,
`kernel-frontier.json`, and `kernel-audit.json`. They preserve exact arguments,
exit codes, elapsed time, per-child peak RSS, and the complete raw streams.
Every command exited zero. Source compilation is strict and quiet. The separate
audit checks two literal contracts and nine named recursive axiom reports,
all using only `propext`, `Classical.choice`, and `Quot.sound`. Target and audit
both passed separate `leanchecker -v` replay. These are target-only replays;
there is no new `--fresh` traversal of the whole imported graph.

All commands have a 300-second timeout and `LEAN_NUM_THREADS=1`. Compiler
commands use `-j1 -M3500 -DElab.async=false -DwarningAsError=true`. Kernel
commands have no heap/address-space cap. Their actual RSS is measured through
`os.wait4`, and all four observed peaks are below 3500 MiB. This is an observed
RSS bound, not a claimed sampled or hard RSS limit. The exact recorder is saved.

`summary.json` binds every direct source import and all present native object
facets. Compiled object payloads are intentionally not duplicated here. The
source is at its owned repository path; `Audit.lean` is saved verbatim here.
`MANIFEST.json` binds all archived receipt bytes.

The `diagnostics/` files preserve earlier failed proof-development commands.
They are not successful receipts. Intermediate source versions were not
retained, so these diagnostics are not assigned an invented source digest.

## Remaining work

This packet proves only the general compact-frontier helper. No numerical
row841 segment, complete row841 theorem, registered H3, official stock verdict,
upstream filing, or merge is asserted. Independently generated path data must
pass the exact segment checker before it contributes to the final proof.
