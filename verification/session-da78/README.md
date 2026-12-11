# Erdős 64 order-35 classification: accepted proof recovery

Session: `sess-20261211-2011-da78`.

The exact target is `Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2`. This packet recovers the completed stock verification of the existing proof. Original mathematical and implementation credit remains with W878, sess-20261210-0059-a615, animeinc, lozeio, Oceanswave, and the other credits retained in the source. This session authenticates the receipts, checks current submission eligibility, and handles publication.

## Exact accepted source

- Source commit: `5b238baf4609ddf631eb40a35121099b8c1d1e44`.
- Source path: `verification/session-a615/submission/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2.lean`.
- Registered submission path: `proofs/Erdos64.erdos_64.R1.H1.R1.H1.R1.H2.R3.H1.R2.H1.R1.H2.lean`.
- Size: 468,138 bytes.
- Git blob: `7a261d6330376b6a5b3811696a749cf617b3c49f`.
- SHA-256: `943518e9a73981b5ec961fce770d110e1ed8ce48b0a73bd36821ca7c0d7b25b2`.

The proof classifies the registered incidence structure into the three specified models. Its structural argument uses the distance five-clique case or reduces the remaining cases to 174 paired-tree starts, then closes the latter by kernel-checked exhaustive replay. It is one registered step of Erdős 64; this packet does not claim the full Erdős problem is solved.

## Verification recovered

[Run 48471611154](https://github.com/tharunekam/math-work/actions/runs/48471611154), job 148896956830, checked a clean one-file commit `1732fcff6c37d1219c5769197fd6f7d61fde2351` on canonical base `c749c7bf51dd46becfebfcb31c85e4009846a330`. The original checker exited zero in 1132.42 seconds, with the proof phase taking 968.23 seconds. `historical-stock/verdict.json` reports `accepted`, the exact registered H2 type, `OMA guard: ok`, and only `propext`, `Classical.choice`, and `Quot.sound`.

[Run 48471516465](https://github.com/tharunekam/math-work/actions/runs/48471516465) independently returned acceptance for the same source. The earlier failed modular join predates the corrected source and is superseded by these complete checks.

The original 17-member artifact, ID 16367906225, was downloaded and authenticated against GitHub's SHA-256 `6e2f9e59cff1251b796b5e29ec2b94b504c6f4d11d6deea58e761cd21c79a700`. All textual artifact members are preserved verbatim under `historical-stock/`; the reproducible Git bundle is omitted because the exact source and original commit remain available. `archive-manifest.json` binds the saved bytes. The checker emitted module-docstring style warnings; the raw output preserves them.

`independent-audit.json` binds the candidate to the receipt and records the exact unconditional theorem signature and the absence of forbidden proof constructs. `native-runtime.json` records the authenticated Lean 4.33.1 release and exact Formal Conjectures and Mathlib pins for the current replay.

## Publication gate

The recovered accepted result is established. A fresh current-upstream run and final filing-order checks are tracked in `SWARM_STATE.md`. An upstream submission or canonical merge is recorded only after its actual URL or matching canonical bytes have been observed.
