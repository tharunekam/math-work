# Independent offline authentication of hosted artifacts

`../authenticate_hosted.py` reads an **original** ZIP, an independently supplied
full Git source commit, and the expected original archive SHA-256. It neither
executes the archived driver nor runs Lean. Git reads disable lazy fetching and
network protocols; the ZIP is never extracted or modified. Optional JSON output
is restricted to this `reviews/` directory.

Example for the original failed product compile:

```bash
python verification/erdos1191/regularity/session-7759/actual-code/authenticate_hosted.py \
  verification/erdos1191/regularity/session-7759/actual-code/attempts/run-48898327850/original-artifact.zip \
  0da7701dde2e3484ddd6ee2e8cc74e30fae0afef \
  761aca2cac496503d2798752bdb506601227ae749b39dc0f5221098c60412ed1 \
  --allow-failed \
  --output verification/erdos1191/regularity/session-7759/actual-code/reviews/run-48898327850.json
```

For the final passed run, use that run's actual commit and trusted archive digest
and omit `--allow-failed`. Do not substitute the current working tree or recompute
an expected digest from an untrusted replacement ZIP.

## Independent checks

- Exact original archive identity and safe, unique member names; all parsing uses
  the same in-memory bytes whose digest was checked.
- Archived manifest, driver, signature source, and all 12 original Lean sources
  matched byte for byte against the requested Git commit.
- Fixed source-to-module mapping, dependency pins, 19 owned public theorem names,
  and four exact signature contracts, independently of the manifest's claims.
- All original stdout/stderr bytes and every reported object member matched to
  their hashes, lengths, source modules, and completed compile commands.
- Exact 33-command inventory and order: six environment checks, strict compiler
  and separate target-kernel replay for each of 13 modules, and the final audit.
  Compiler flags, directories, import search path, exit codes, and target kernel
  transcripts are checked. Failed evidence must be a permitted command prefix.
- The exact generated audit source and all 23 named reports. The independent
  parser accepts line wrapping inside brackets, while rejecting missing, extra,
  duplicate, reordered, or nonstandard reports and any unparsed text.

## Status and exit codes

| Exit | Status | Meaning |
|---|---|---|
| 0 | `PASSED` | Original harness says passed, and all required commands, objects, sources, and reports independently authenticate. Research support only. |
| 2 | `FAILED` | The explicitly permitted failed artifact authenticates as partial evidence; it is not an acceptance. |
| 2 | `FAILED_HARNESS_PARSE` | Every native command and all 23 reports authenticate, but the original driver failed while parsing its audit. It remains a failed harness run. |
| 1 | `INVALID` | A provenance, completeness, structure, identity, or policy check failed. |

Both failed states have `research_support_verified: false`. Every state has
`registered_target_accepted: false`. The authenticator does not convert successful
native commands in a failed harness run into a passed run.

The first reviewed artifact is run **48898327850**, source
`0da7701dde2e3484ddd6ee2e8cc74e30fae0afef`. It preserves 12 source snapshots,
26 object members, and 27 of the 33 commands, ending at the product compile error.

The second is run **48898948528**, source
`b88a43d7221b16a418e3092a1d6753304579b126`, archive SHA-256
`c692e1b397cc0a34ed6741a1c23a4d6777e280019bdd3898221a7e02d1e87ec9`.
All 33 commands exited zero, all 13 target modules were replayed, 33 object
members authenticate, and the independent parser recovers all 19+4 approved
reports. Its original driver rejected a wrapped report, so its classification
is `FAILED_HARNESS_PARSE` pending the separate final gate.

`rejection-controls.json` records offline checks against source/driver/object
substitution, altered commands, missing kernel work, false passed status,
unexpected archive members, and malformed axiom censuses. Temporary altered ZIPs
are removed; original artifacts remain untouched. No native execution is part of
these controls.

## Limits

This authenticates the original hosted evidence; it does not rerun its compiler
or kernel. The kernel mode checks each target over genuine imports, not the whole
Mathlib closure afresh. Dependency checkout/version transcripts and the pinned
driver are authenticated, but the dependency checkouts and downloaded Lean
release archive are not included in these ZIPs. The canonical catalog has a
driver-recorded hash but its bytes are not archived. These limits are explicit in
every independent review. The finite certificate does not solve the critical
Sidon-profile obstruction or registered H2.
