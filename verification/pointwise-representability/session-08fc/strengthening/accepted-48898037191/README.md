# Accepted Sun product strengthening

Session `sess-20261211-2258-08fc`.

[Run 48898037191](https://github.com/tharunekam/math-work/actions/runs/48898037191)
accepted source commit `cc50b44c371554dc62b79e1952c351defc628047`, with the
candidate sources pinned at `78b54fd2a244cc89a74e805faf07a28163507b0e`.

The three original product-norm dependencies and the new `SunSpacedProduct08fc`,
`SunRowNorm08fc`, and `SunExclusivePrimes08fc` compiled from their original
committed bytes with warnings treated as errors and both implicit-binder
settings disabled. All six source compilations produced empty diagnostics.

The accepted closure contains 23 public theorems, including 14 new public
strengthening theorems, and eight private helpers. The verifier also compiled
16 independently stated type contracts, checked 39 named type/axiom pairs,
and replayed the complete final contract environment with the official
`leanchecker --fresh --verbose`. The fresh kernel replay completed with exit
code 0 in 232.95 seconds. Every one of the 46 recorded commands exited 0.
Only `propext`, `Classical.choice`, and `Quot.sound` occurred in the permitted
named axiom reports. This fresh replay uses Lean's kernel; it is not a claim
of verification by a different implementation.

The new results establish progression-product bounds for ordered inert
factors, sufficient conditions for a residual to be a sum of two squares,
and an exclusive-prime count and progression lower bound on a positive
norm-correcting multiplier. Their hypotheses remain explicit. They do not
construct the required global multiplier or solve the registered conjecture.

## Exact evidence

`artifact.zip` is the exact 512,392-byte GitHub artifact, obtained through the
GitHub connector. Its SHA-256 is
`280d450d6a68ef3f632337642ad942396adf8055bfd88f666b356fa23a230249`.
GitHub artifact ID: `16581153012`.

The `raw/` directory preserves all 117 original archive members without edits,
including source files, compiled objects, the request, full receipt, exact
commands, raw stdout/stderr, named type and axiom reports, and kernel output.
The complete command lines and pinned Lean/Mathlib versions are recorded in
`raw/receipt.json`.

The pinned request SHA-256 is
`6643745a4ccf9b2f19889718f6236130c4be71f19276a304caa6e6abff43b50d`.
`provenance.json` records the run/job/artifact identities and the independent
artifact checks. The ZIP size and digest, all command stream digests, source
SHA-256 and Git blob identities, compiled-object digests, raw contract
composition, and every `SHA256SUMS` member were reproduced after extraction.

The earlier failure remains intact in `../failed-48896952086/`. Its repair
changed only the finite-set proof body; theorem signatures, independent
contracts, and strict verification settings were preserved.
