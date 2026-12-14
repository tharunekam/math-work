# Independent Group0 artifact-authenticator review

Session: `sess-20261214-0410-df99`.

**Result: INDEPENDENT_READER_REVIEW_PASS_ACTUAL_ARTIFACT_PENDING.**
The review completed 175 checks with zero failures and empty stderr. No actual
Group0 artifact was available or authenticated, and no theorem acceptance is
inferred from this software review.

Reviewed `authenticate.py` SHA-256:
`53fd09047061b0ca7f142d01b1822c6a8086c474359ab8d5a1331ea3c1343aba`.
The exact bytes are retained as `authenticate-reviewed-snapshot.py`.

## Exact live binding

- Activation: `98b1876804f7b45cf6fa50340a866d4ae684c423`.
- Run: `49215516278`, attempt 1.
- Workflow: `453009188`; job: `151404930457`.
- Actual artifact ID and final run/job/artifact metadata remain pending.

The reader requires those identifiers explicitly and compares them with fresh,
independently collected GitHub API metadata. Metadata must come from outside
the ZIP; the reader deliberately performs no network requests itself.

## Evidence reviewed

The frozen driver, request, workflow, formal lakefile and independent linter
receipt match their pinned hashes. All three control files and all ten
candidate/validation sources match the actual activation Git tree. All 109
trusted input paths, comprising 103 upstream files and six canonical ancestors,
match the pinned canonical Git tree. The runtime lakefile matches the exact
formal-conjectures commit.

The complete current uploaded gate has 75 visible files and one unambiguous
`gate/request.json` anchor. The authenticator compares its entire inventory and
each file's identity against the actual activation commit, independently of
the result directory.

The historical Group366 artifact format has 363 ZIP members: 348 indexed
result files, one checksum file, and fourteen uploaded gate files. Its indexed
result files total 109,160,228 uncompressed bytes, within the reader's stream
limits. Three authentic historical command formats—stock, native compiler,
and independent kernel—were accepted by the exact nested `check_command`
function extracted from the reviewed reader. This establishes format
compatibility only; no historical proof result is used as Group0 evidence.

Ten bounded negative command tests were rejected, including incomplete or
nonzero commands, changed arguments/directories/timeouts, removed timeout
wrapping, mismatched stream hashes, timestamps outside the actual job,
inconsistent measured duration, and a nonzero measured GNU-time exit even
when the resource-stream hash is consistently updated.

## Acceptance and failure paths

Manual and executable review confirm that complete acceptance requires all six
stock stages, fourteen native compiler/kernel pairs, sixteen literal type
examples, twenty-eight ordered named axiom reports, and thirty-four actual
command receipts. All raw stream identities, source positions, runtime and
dependency locks, project configuration, canonical seeds, native imports,
object sidecars, and before/after invariants are bound. Only standard
`propext`, `Classical.choice`, and `Quot.sound` are permitted.

Missing or incomplete receipts return without theorem acceptance. Actions
success alone cannot set the acceptance flags. There is one positive report
transition after the complete stock/native checks; exceptions and a failed
final ZIP hash check reset every theorem-acceptance flag. Group0's exact scope
remains separate from all-990, registered-root and publication completion.

ZIP paths, normalization, duplicate names, NUL truncation, symlinks, special
files, encryption and resource bounds are checked before result text is
retained. Every file is streamed through CRC and hash checks, every checksum
entry is verified, and directory/file entry metadata is inventoried separately.

## Finding resolved during review

The initial missing-summary branch omitted root-level `setup/` files, so a
flattened early-failure upload could lose its extracted setup diagnostics.
This did not permit acceptance. The author added `setup/` retention, and the
review confirmed that the final change did not alter any acceptance condition.
The author also added a complete ZIP-entry metadata inventory. The reviewed
snapshot includes both changes and the earlier NUL-normalization rejection.

No blocking findings remain. Actual final metadata and the original Group0
ZIP must still pass this exact reviewed reader before Group0 is marked proved.

## Files

`review.json` records the bounded conclusion, identities, coverage and limits;
`checks.json` records every evaluated assertion. `review_authenticator.py`
reproduces this independent review. `review.stdout` and `review.stderr` are its
raw output. Historical files and three raw format samples are retained solely
for reproducible parser/packaging checks. No author script, proof source,
shared ledger, remote repository, or workflow was modified by this review.
