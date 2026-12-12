# Accepted Sun product application

Session `sess-20261211-2258-08fc`.

[Run 48895375679](https://github.com/tharunekam/math-work/actions/runs/48895375679)
accepted event commit `8fd471eebfd995499ff53e68931678f28ee0ae25`, with the
candidate sources pinned at `5d7382917822fb0b746c28b6c622dc3f90d4e510`.

The verifier rebuilt all 48 original prerequisite modules and the new
`SunProductApplication08fc` from their exact committed source bytes. All 49
compilations passed with warnings treated as errors. The new application and
its independent contracts also used strict implicit-binder settings. The
original numerical constants, definitions, proof bodies and source hashes
were preserved.

The accepted closure contains 327 public theorems, including the five new
application theorems, and 691 private helpers. Eleven independent contracts
compiled, and all 338 named type/axiom pairs passed the standard axiom gate.
The complete final contract environment was replayed by the official
`leanchecker --fresh --verbose` with exit code 0 in 1,632.203 seconds. All
132 recorded commands exited 0. This is a fresh replay using Lean's kernel,
not verification by a different kernel implementation.

The new application converts actual screened residual witnesses into the
original restricted four-square representation when the explicit product
certificate and bound hold. Conversely, a counterexample must pay the product
bound on every subset of the supplied residual family. The positive multiplier
and norm certificate remain explicit hypotheses. The registered conjecture is
still open; no official stock-checker or root-problem acceptance is claimed.

## Complete authenticated artifact

The original artifact is the exact 21,717,903-byte GitHub ZIP, obtained through
the GitHub connector. Its SHA-256 is
`c2292279cd12b3cc48a7141a05bb155c7be8fe4a3269a0e5de600ab95f5c0e44`.
GitHub artifact ID: `16580574929`.

The Git packet stores that ZIP losslessly as 21 ordered binary parts in
`archive-parts/`, each at most 1 MiB. Its manifest records every part's byte
length and SHA-256, its order, and the complete ZIP length and digest. Every
one of the original 387 archive members, including every compiled object,
is preserved in those parts. Their uncompressed content totals 82,556,244
bytes.

To recreate the exact original ZIP in a new file, from this packet directory:

```text
python reconstruct.py reconstructed-artifact.zip
```

The script uses no shell, verifies every part and the complete ZIP, and
refuses to overwrite an existing destination. The destination's parent
directory must already exist.

The Git `raw/` view retains textual/source/receipt/log members, including
exact command lines, runtime pins, type and axiom reports, and the full
fresh-kernel output. Duplicate extracted compiled objects (`.olean`,
`.olean.private`, `.olean.server`, `.ir`, `.ir.sig`, and `.ilean`) and the monolithic
`artifact.zip` remain local only. No original raw file was deleted or
changed; the complete original extraction is preserved locally, and every
omitted duplicate is recoverable byte-for-byte from the multipart ZIP.
`stage-paths.json` gives the explicit Git staging list and these exclusions.

`independent-authentication.json` records the successful offline run of
`../verify_received_artifact.py`. It checked the original ZIP digest and CRCs,
every artifact-manifest entry, all 264 recorded stdout/stderr streams, immutable
source bytes against both the candidate and event Git trees, compiler flags,
native executable and dependency pins, the complete source/object census,
the raw 338 type/axiom pairs, and the final fresh-kernel command and output.
The generated authentication report is outside `raw/`, keeping the local
full extraction an exact copy of the original archive members. The report
was produced against that complete extraction before the multipart staging
list was prepared.

The pinned request SHA-256 is
`32bb9eb357211f4600738390b2391e31c1b22389abc5af64429dd9a72c8df5d9`.
`provenance.json` links the event, source checkpoint, artifact, request,
authenticator, and authentication-report digests.
