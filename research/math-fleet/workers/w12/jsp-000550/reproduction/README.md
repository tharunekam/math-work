# Source-only reproduction

`research-sources.tar.gz` contains the exact relative `search2/`, `general/`,
and `a/` source/receipt layout. `ARCHIVE_MANIFEST.json` lists every member and
its SHA-256. It contains no executable binaries, Lean objects, or third-party
paper text. Extract into a new directory, then follow `search2/REPRODUCE.md`.
Some calculations cover more than a hundred million necessary directions;
their smaller independent controls are separately available.

The readable `all-length/` directory exposes the new source and proof files.
Large raw receipts needed by its drivers are included in the archive, not
silently omitted from reproduction. Legacy source versions and receipts remain
under `search/` and `complete-search/` for historical comparison.

## Lean

All checked Lean sources are under `../lean/`. With the runtime from this
session, run from the packet directory:

```sh
python3 c/replay_k5_certificate.py --source-dir lean \
  --runner reproduction/run_lean.py --out /tmp/jsp550-k5-replay.json
```

The runner uses the existing pinned cache and its shared runtime lock. For a
different installation, set its RUNTIME constant to that installation's root;
keep the pins below and do not bypass a shared runtime's lock. The proof
sources themselves require no local-path changes. The replayer builds every
local module from source in a new temporary directory.

- Lean 4.33.1, compiler commit 819816b2e0a3bf405af45ae5c7af2491d8f5bee6.
- Formal Conjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53.
- Mathlib 0df444a360eaa60ab8c11dca51a86af692955474.

The separate all-length modules use this additional order after IntervalDefect:
Transport, GeneralDefect, PeriodicDefect, ExtremalDefect. They have their own
exit-zero receipts and exact local-import hashes. The sixteen-module clean
replay is specifically the bounded length-five proof, not those additional
modules or the whole original conjecture.
