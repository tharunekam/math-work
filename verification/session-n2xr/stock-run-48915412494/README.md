# E64 V7 authenticated actual-fork stock acceptance

Session: `sess-20261211-2304-n2xr`.

This directory preserves run `48915412494`, job `150441057795`, at immutable worker `889438831b4982657b2bcda264ed5cda8302020f`. The unchanged canonical stock checker accepted the exact bounded-parent statement from the actual submission fork with exit code 0. Diagnostics contain zero errors, zero warnings, and three audit information records. The only reported axiom dependencies are `Classical.choice`, `Quot.sound`, and `propext`. The stock check took 1248.18511907 seconds, without a prebuild retry.

## Actual submission identity

- Repository: `tharunekam/open-math-agents`
- Branch prepared for publication: `submission/erdos64-parent-sess-20261211-2304-n2xr`
- Actual tested commit: `fe0c9fe5ca86b0d7f9fe746e85dfb12fd8b729ab`
- Actual tested tree: `93b024d561903560899db51c1c3c3cc7d8654b81`
- Sole canonical parent: `c222c2e6059b7489cb6a4632beb43a73ba3f210b`
- Exact added file: `proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.lean`
- Source: 523692 bytes, SHA-256 `3900e4f360ea71dff97c25ae535409860cd44d3a3b1a73f0ca45cddefe3cd409`, Git blob `39c726bdf4a8ca45ba101a460c9cd6bca2aa35d5`

The before/after submission binding requires this actual commit, its tree and sole parent, an exact one-file regular proof addition, and matching committed/evidence/worktree/archived source bytes. The full canonical tools tree is `a5c506804bdf1b324f0661b44ec58f93eab1952b`; the catalog blob is `9c9b1d20803851094031450fef9edfa7c1ff393a`. This source is byte-identical to the earlier accepted initial staging run `48911708273`. No synthetic commit is substituted for the real fork identity.

## Evidence and reconstruction

`artifact.zip` is the original GitHub artifact (ID `16592180956`), 180121 bytes, SHA-256 `5190e92bd7e68e5fab5ef47535c90fd521488ff003e38b753bb7b5c3fafe37ff`. It contains all 25 regular archived members, including the exact proof, raw stdout/stderr, commands, verdict, receipt, both actual-fork bindings, and `SHA256SUMS.json` binding all 24 other members. Selected readable copies may be committed alongside the ZIP; extract the ZIP into `archive/` to reconstruct every indexed member.

`authenticate-artifact.py` checks external GitHub metadata, immutable manifest/workflow/driver identities, every indexed member, source and receipt bindings, and unchanged canonical trusted objects. `diagnostics.json` is the read-only stock parser output. `review-completed.py` additionally binds the archived receipt to the raw job log and checks the exact-position guard, nonce and axiom report. `independent-review.json` records those results. The official verdict remains authoritative. The adapter received a separate independent review before execution; its report is `adapter-independent-review.json`.

This packet authenticates actual-fork acceptance. It does not claim an upstream PR, merge, or leaderboard credit. No source, shared ledger, workflow, manifest or remote ref was changed by the terminal authentication.
