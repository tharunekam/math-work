# Persistent Lean development checks

`lean_session.py` keeps one Lean editor document open so repeated edits can reuse
imports. It does not edit the source file supplied to `check`, and it does not
replace an independent command-line check or the unchanged upstream checker.

Start a session through `exec_command` with `tty=true`:

```bash
python3 -u toolchain/lean_session.py \
  --document /workspace/scratch/82b69a118bf2/research/erdos77/RootDevelopment.lean \
  --search-path /workspace/scratch/82b69a118bf2/research/erdos77/build-critical \
  --search-path /tmp/oma-82b69a118bf2-ramsey
```

Give each agent a different `--document` path. The document is an in-memory
editor buffer; the path need not already contain a file. Its parent must exist.
The optional search paths contain compiled local imports. Pinned Mathlib and FC
paths are read from `environment.json`.

Send one JSON line with `write_stdin` for each edit:

```json
{"action":"check","source":"/workspace/scratch/82b69a118bf2/research/erdos77/CriticalCover.lean"}
```

Inline text is also accepted through a `text` field instead of `source`.
Keeping the import header unchanged permits reuse. A changed header can require
another cold import.

Each result contains its document version, source SHA256, diagnostics, elapsed
time, and `complete`/`ok` fields. A result is complete only after both matching
versioned file-progress completion and Lean's `$/lean/waitForILeans` barrier.
Errors and warnings prevent `ok=true`. The client does not accept workspace edit
requests from the server. It handles only one document and limits source size to
512 KiB, LSP frames to 64 MiB, and each request to 1,800 seconds by default.

Results and server stderr are written beside the document with
`.server.results.jsonl` and `.server.stderr.log` suffixes.

Close the session when finished:

```json
{"action":"close"}
```

EOF also closes it. Cleanup shuts down only the Lean process group created by
this client.

## Initial validation

The initial smoke used an unchanged `Mathlib.Data.Nat.Basic` header for three
successive versions of one document:

| Version | Proof | Result | Seconds |
|---|---|---|---:|
| 1 | `n + 0 = n` by `rfl` | complete, no diagnostics | 28.378 |
| 2 | `1 = 2` by `rfl` | complete, correctly rejected | 0.338 |
| 3 | `1 + 1 = 2` by `rfl` | complete, old error cleared | 0.207 |

The helper was implemented against the installed Lean 4.33.1 sources:
`Lean/Server/Utils.lean`, `Lean/Server/FileWorker.lean`,
`Lean/Server/Watchdog.lean`, and `Lean/Data/Lsp/Extra.lean`. Those sources specify
versioned diagnostics/progress and the completion barrier.
