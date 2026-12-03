# Bounded publication isolation audit

Reviewer: `/root/github_triage`. Disposition: **no observed credential or
unrelated proprietary-content disclosure in the selected publication artifacts;
two small integrity/hardening corrections recommended.** This is an artifact
audit, not an environment-wide confidentiality guarantee.

## Exact scope

Only the following commits in `tharunekam/open-math-agents` were inspected:

| Commit | Purpose | Changed blob versions |
| --- | --- | ---: |
| `0a3466d4448923284b8f5b098284a66a3a8963fd` | w03 mathematical proof and coordinator review evidence | 26 |
| `95e0cd5dde9320d65cb3f833b3f76531f3d1c4ff` | Current scope, handoff, portable coordinator deployment | 5 |
| `c070ce9f8c0226f29e773d4df98767737c1993ad` | Deployment and adapter identity metadata | 2 |
| `24a85a5416c5ab34cdaa67583aa78110d6c1fbd5` | Configuration readback evidence | 2 |
| `a761af07d21728f84a8e1387eb6e7969ad7db078` | w03 completion and checkpoint | 2 |

The audit read **37 changed Git blob versions plus the three members of the
explicit evidence ZIP**, totaling **1,423,321 bytes** including archive and
decompressed evidence. Exact file paths, Git blob IDs, byte lengths and SHA256
hashes are recorded in `RAW_FINDINGS_REDACTED.json`; the commit/path allowlist
is in `COMMIT_FILE_ALLOWLIST.json`.

Reads were through the selected repository's immutable Git objects. No other
repository, unrelated task, credential directory, other conversation, or Library
was inspected. No remote writes, messages, report publication, secret rotation,
or history rewriting were performed.

The local checkout's `origin` was also checked without logging its raw URL:
its host is `github.com`, its repository suffix matches the authorized project,
and it contains no URL userinfo. `LOCAL_REMOTE_BINDING.json` preserves this
limited repository-routing check.

## Findings

### 1. No secret or unrelated-project payload found in the bounded artifacts

The scan found **zero credential-pattern candidates** and **zero populated
private automation/conversation/account identifier fields**. Checks included
private-key blocks, common GitHub/API/cloud token forms, bearer/JWT-like values,
credential assignments, credentials in URL userinfo, and signed or credential
query strings. Candidate reporting stores only locations and fingerprints,
never a candidate value.

Manual content and destination review found the newly published files to be
mathematical research, coordinator source, tests, and project-specific evidence.
There are no unexpected credential/configuration directories, hidden archive
members, unrelated codebase files, or unfamiliar external service endpoints in
the selected change lists. The configuration receipt publishes task titles and
prompt hashes, not private task or account IDs.

Six absolute filesystem references occur in the coordinator result and fixture
manifests. Every one refers to this task's current workspace and the selected
project/adapter files. They are provenance paths, not credentials or references
to another workspace. No noncurrent workspace reference was found. These paths
can be normalized in future public reports as metadata hygiene; the audit does
not treat them as evidence of proprietary data disclosure.

Public worker run IDs and fencing generations in the saved CONTROL fixture are
coordination metadata. They are not authentication tokens for GitHub or an
external claim service. Their presence is expected in the exact original
registry snapshot used for differential verification.

### 2. One evidence-manifest coverage omission

At research commit `0a3466d4448923284b8f5b098284a66a3a8963fd`, every one of the
**23 declared evidence files** matches its recorded SHA256 and byte size.
However, the following additional published run file is absent from that
manifest's `files` array:

`coordinator/review/fixtures/MANIFEST.json`

Its exact identity is:

- Bytes: **825**.
- SHA256: `eb06a4ba2e024fc49324e04182c76a45b90271cd8774ea4a42188cefabb7235b`.
- Git blob: `22cdbbc4c8cb5fdee67238cee785588fba7764b6`.

This is an integrity/completeness omission, not a detected leak. Add the entry
to the run manifest. The manifest itself may remain conventionally excluded
from its own hash list. The later standalone completion artifact is outside
the first commit's original evidence inventory and was audited separately.

The ZIP's SHA256 is
`d9c0c51e201ec013c5c723a3886ef1668d864eef0e4013c3fe5a97b23c47d67b`.
Its contents are exactly:

- `fixtures/cases.json`
- `fixtures/python-golden.json`
- `js-results.json`

All three member paths are relative and traversal-free; no symlink or extra
member was found. The contents were decompressed and scanned, not merely
accepted on the basis of the archive's filename.

### 3. Move the loader's metadata check before evaluation

The active coordinator documentation contains the intended immutable source
pin, exact SHA256 and Git blob identity, and explicit same-repository fetch
instructions. However, its example currently evaluates `adapterSourceText`
before checking the connector-reported blob against the fixed expected blob.

Move that fixed metadata equality check before `eval`. Retain the subsequent
SHA256 and computed Git blob checks. This makes a mismatched connector response
fail before evaluation and changes neither the adapter source nor its supported
operations. It is a hardening correction; the audited source has no network or
filesystem APIs, and no actual data exposure was observed.

The affected active document is
`research/math-fleet/tools/COORDINATOR_WORKER.md`, from commit
`95e0cd5dde9320d65cb3f833b3f76531f3d1c4ff`, SHA256
`210b621c70da9538587fb5119af9565cb1c1f7a4d84065b0f0624d619ec19f81`.
The frozen research-package copy records the historical reviewed instructions;
it need not be silently rewritten. A forward correction to the active guide
preserves the original evidence identity.

The executable adapter's SHA256 remains
`8092f0bc5a5ed29cf083120fa4d876b712c3f1d60ac9facb5a5d7f1b43f9f622`,
Git blob `e5d4552f876ef8ea58dec4075c5d2ba22e54e0bb`.

## Cross-repository links and executable destinations

The audit distinguishes citations and inert test data from destinations to
which a program or worker is directed to send data.

| Reference class | Observation | Interpretation |
| --- | --- | --- |
| Authorized repository | 111 URL occurrences naming `tharunekam/open-math-agents` | Project evidence and same-repository deployment/readback links |
| Historical public mathematical project | 17 occurrences of the same public PR112729 URL in the frozen CONTROL fixture and derived test cases/results | Retained provenance/test data, not network calls or new authorization |
| Reference Python coordinator | Historical `upstream_repository` literal and URL-validation regexes | Offline oracle preserved for parity tests; no transport code |
| Mathematical sources | DOI/publisher, arXiv, OEIS and institutional-paper URLs | Public literature citations supporting the mathematics |
| Portable adapter | No network or filesystem APIs | Offline proposal calculation only |
| Validation harnesses | Local Python/Node file reads, writes and subprocess execution | Reproduction within supplied artifact paths; no outbound upload/download code |

Two raw URL-regex matches with hostname text `github` are fragments of escaped
Python regular expressions, not actual destinations. They are retained in the
machine evidence but excluded from the destination interpretation.

`CURRENT_USER_SCOPE.md` explicitly requires all project GitHub reads/writes and
handoffs to remain in the authorized repository and states that old upstream
instructions are historical. Its SHA256 is
`1d135abb7661415f1cfbbf508ccb24511071b04a84fd7fa3ae3d0ffb7ddc783b`.
The new guide's executable adapter source is fetched only from the selected
repository at an immutable commit. No newly added workflow, external upload
destination, outbound HTTP client, `git push` command, or cross-repository tool
call was found in these publications.

The current live automation prompts and preexisting files were outside this
audit's explicit commit scope. The scope file overrides historical references,
but this report does not assert that every old prompt in the account was
independently checked or that every future worker will comply. The parent is
handling any separate prompt cleanup.

## Assurance boundary

The supported conclusion is: **within the exact newly published artifacts
enumerated here, the audit found no credentials or unrelated proprietary
material, and no executable destination outside the authorized repository.**
The two corrections improve manifest completeness and loader ordering.

Pattern checks and manual review cannot prove the absence of every possible
secret encoding or guarantee future behavior. No environment-wide search was
performed to manufacture such a guarantee. The audit intentionally preserves
the user's repository and data-isolation boundary.
