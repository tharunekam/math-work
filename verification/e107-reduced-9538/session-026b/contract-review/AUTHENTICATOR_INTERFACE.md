# E107 actual-run authenticator interface

The frozen reader is `authenticate_root_gate.py`, 44,328 bytes, SHA256
`3ad7261bd439b3171c3ea24522d0ce8d2c3d959291f3ea6203e052edbeb74766`,
Git blob `2415207005242f75d1e896be70b4ffcc08a57924`. The separately retained
`failed-run-authenticator-executed.py` has identical bytes. Independent peer
review by session026b/audit_prs passed before the final actual invocation.

## Current fixed scope and observed result

This reader is fixed to run49245550457, attempt1, job151502427323,
workflow453208432, executing commit
`4b3756142ba2068423421c503784e05f8b9a4171`. It cannot authenticate a later
successful retry without a separately reviewed change to those exact identities
and the executed control pins.

The actual compact authentication completed with exit2 under `--require-pass`.
It authenticated the source-bound failed prefix: all25 pinned runtime bootstrap
commands succeeded; Q1 strict compilation exited0 with empty stdout/stderr;
Q1 kernel replay exited1 because it could not execute external process `lean`.
No Q2 or final Audit command ran. Q1 and Q2 proof acceptance remain false.

Final receipt: `failed-run-authentication-raw.json`, 6,404 bytes, SHA256
`e0dc51366d7f9c3d80c89468ce73c9b9ca4ede4c2ca8e88a1c9b8115660e35e3`.
The invocation and actual raw streams are retained as
`failed-run-auth-command-raw.json` and
`failed-run-authentication-raw.{stdout,stderr}`. Empty stderr is genuine.
Full binary payload authentication and separate job-log authentication are both
explicitly false. The complete compact artifact and actual REST metadata remain
the evidence boundary for this failure diagnosis.

## Required assets and CLI

The reader uses Python's standard library. It never executes Lean, a checker,
archived code, or a workflow. Its only subprocess is read-only `git show` for
immutable hosted controls and the six reviewed closure sources. The Git checkout
must make the executing control commit and source commit
`02debd1b82682de8c110cbc7f93986bebf99f1ac` available.

```bash
python3 -I authenticate_root_gate.py \
  --text-zip /actual/compact.zip \
  --run-json /actual/run.json \
  --jobs-json /actual/jobs.json \
  --artifacts-json /actual/artifacts-raw.json \
  --repo /readonly/math-work \
  --output /new/authentication.json \
  --require-pass
```

The three metadata files must be genuine raw GitHub API results. Jobs and artifact
lists must retain their actual `total_count`; a normalized connector list is not
silently repaired. The output path must not exist. `--job-log /actual/job.log` is
optional. When supplied, its full BEGIN/chunk/END text export is independently
matched byte-for-byte to the artifact. When absent, the receipt explicitly says
that no separate job log was authenticated. The actual log endpoint failed twice
for this large export; no log was invented or reconstructed.

Exit0 means the selected authentication mode completed. Exit1 means rejection or
incomplete evidence. Exit2 means an authenticated failed native prefix under
`--require-pass`; omitting that flag permits exit0 for truthful authentication of
a failure. Inspect the status and boundary fields, not the exit code alone.

## Full mode for a future successful run

After the next actual run's identities and changed control bytes are observed,
create and independently review a distinct adapted reader. Keep this executed
failure reader and all its outputs unchanged.

For a successful run, add:

```bash
  --full-zip /actual/full.zip \
  --serializer-source /reviewed/lean-module.cpp
```

The local full-ZIP mode does not load the remote range helper or perform artifact
network requests. It verifies the whole API-bound ZIP digest, every indexed
payload and CRC, all native object families and their pinned serializer headers,
the eleven original nested ZIPs and their CRCs, exact original source/object
records, selected69-module direct-import loader coherence, and the single
Group0 stock/native canonical prefix. It distinguishes those69 reused modules
from six freshly compiled/replayed modules. The old source graph's planning
estimate of75 fresh pairs is never used as an actual runtime count.

An optional streaming source is available instead of `--full-zip`:

```bash
  --full-url-file /private/full-download-url.txt \
  --range-helper /reviewed/remote_zip.py \
  --range-helper-sha256 7fb04b8c2a93e186a4ccd49dbc61aa212b4af9af1770379a5eb6eb8b17fadcf5 \
  --serializer-source /reviewed/lean-module.cpp
```

The helper hash is hardcoded as well as checked against the CLI value before
importing. Its41 offline scenarios passed independent review. URLs are supplied
through a file rather than printed as invocation arguments.

The successful full branch has received static peer review but has not executed
against a successful E107 artifact. The known failed run deliberately follows
the failed-prefix branch and does not authenticate full binaries even if a full
ZIP option is supplied. A large hosted authentication job for that failure is
unnecessary for the established PATH diagnosis.

The official Lean serializer source is29,583 bytes, SHA256
`a78bb4583a9746dea78570c1885500356da9bd1ecebdcb199645cf42709d890d`, Git blob
`be31567876a7965f01e6ff17f19709298b70caa8`, from Lean compiler
`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`. Runtime executable and Mathlib payloads
remain the explicitly pinned standard-runtime boundary. Native acceptance is
separate from current upstream stock-checker acceptance and publication.

## Earlier authentication-input refusal

The first invocation encountered the normalized `artifacts.json` without
`total_count` and rejected with exit1. Those raw outputs and command metadata
remain unchanged. The exact reader used then is retained as
`first-refusal-authenticator-executed.py`, SHA256
`04f9efc6ca2c1c991e5559a7505201e39fde936e930c3721d975c5e0a9a12b50`.
That source was recovered by reversing the subsequent documented source-only
guard additions; its bytes equal the hash recorded by the actual first
invocation. No Lean result, archive, stdout, stderr, exit code, or other runtime
evidence was reconstructed. The later invocation uses actual raw REST artifact
metadata and the independently reviewed stronger reader.
