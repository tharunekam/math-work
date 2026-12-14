# Group376 outcome reader

The separate bound copy, `audit_artifact.py`, now pins original run
49216859470, attempt 1, workflow 453018114, job 151409191430, and activation
`d7c0ca121346d285a4d892963dd362fc7a4dc702`. All three control copies match
that activation byte-for-byte. `reader-binding.json` records the six exact
constant substitutions. Independent review and the completed original
artifact are still required before any result acceptance.

## Preserved unbound baseline

`audit_artifact.unbound.py` is inert. Its `BOUND` flag is false; run, attempt,
workflow and job identifiers are zero, and the activation hash is unset.
An explicit guard refuses authentication before reading metadata or a ZIP.
No result or activation is authenticated by this preparation.

The draft adapts the independently reviewed Group163 outcome reader to the
frozen Group376 controls. It preserves all original ZIP, source, runtime,
command, native-object, import, diagnostic and axiom checks. The expected
stock premise counts are **4, 4, 3, 0, 0, 0**. The exact conclusion is the
four-premise Case373 quadrant's third obligation, covering cases 376 through
433. Six stock checks, 14 strict compiler/kernel pairs, 16 literal types,
28 ordered named axiom reports, 34 commands and all 109 trusted inputs remain
required. Fresh native objects are replayed with `leanchecker -v`; this does
not claim `--fresh` traversal of an entire import closure.

The copied control files match the frozen candidate hashes. Once the owner
supplies actual activation and run identities, compare those copies against
the actual activation commit, bind the identifiers in a separate
`audit_artifact.py`, and obtain independent review of that binding. Keep this
unbound baseline intact. Only then use the completed original artifact and
fresh direct final GitHub metadata for authentication.

Successful artifact authentication will require all acceptance conditions.
An incomplete archive receives no proof acceptance, and authentication errors
leave completion false. All 990 cases, the registered root and publication
remain outside this group's conclusion.
