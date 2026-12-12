# E107 full canonical packet: independent source review and actual Python lint

Session: `sess-20261211-2248-l8f5`.

**Both the independent source review and the unchanged upstream Python
linter passed for the final 52-file packet.** These results do not assert
Lean elaboration, kernel acceptance, stock acceptance, publication, or a
proved registered theorem. The live three-file prototype gate is a separate
run, and none of its source, request or workflow files was modified here.

The reviewed packet is bound to `packet/full-packet-manifest.json`, SHA256
`e918804698ee0f23113afeccbf1171647097d1393b00fa038b36c234ba504a17`.
It consists of 36 actual proof files and 16 reductions including the root,
17,205,182 source bytes in total. The largest file is 493,034 bytes, below
the unchanged 524,288-byte limit without an exception.

## Mathematical and source review

`audit_sources.py` does not import or execute the packet generator. It
checks every actual candidate's bytes, SHA256 and Git blob against the
frozen manifest, then parses the actual Lean declarations and data. It also
rechecks all source identities at the end.

| Root hypothesis | Required interval | Generated reductions beneath root | Actual proof leaves |
|---|---|---:|---:|
| H1 | `0 ≤ i < 256` | 3 | 6 |
| H2 | `256 ≤ i < 512` | 5 | 13 |
| H3 | `512 ≤ i < 768` | 4 | 11 |
| H4 | `768 ≤ i < 990` | 3 | 6 |

The original root H1 has only the upper-bound premise; its new child
introduces `0 ≤ i` with `Nat.zero_le`. Each other root hypothesis already
has both bounds. All intermediate splits are adjacent, nonempty intervals.
Every one of the 51 child obligations has exactly one provider with the
same interval. The leaves cover precisely `0..989`, once each, and the
import edges form the intended reduction tree.

All fifteen new `RawRefuted` copies are byte-identical to the reviewed
prototype's reconstruction. Their packed number and 990-word array equal
the exact accepted R2 literals. Their proposition body equals the public
`refuted_iff_raw` right-hand side after the intended named-data substitution
and whitespace normalization. It states the actual finite unsatisfiability
condition using standard `Nat`, `Bool`, `Array` and `List` types, with no
oracle or desired-conclusion premise.

The four top-level reductions apply `refuted_iff_raw.mpr`, converting the
standard predicate to the unchanged parent `Refuted` predicate. The eleven
intermediate reductions use definitional equality between identical private
standard-type copies. Every leaf applies `refuted_iff_raw.mp` after proving
the original canonical trace predicate. Its inferred packed/table arguments
are constrained by `rfl` to the same canonical data. Actual Lean elaboration
of this inference remains a hosted gate.

The singleton leaf handles index 255 by deriving `i = 255` from its bounds.
The other 35 leaves enumerate exactly their interval as the disjunction
named `alternatives`, then use `rcases` with one `rfl` branch per index. The
review checks every branch's exact index, table, block names, start ids,
intermediate proof references and final id.

Every actual predicted chunk and every actual trace word matches the
selected input JSON exactly: 990 cases, 1,648 chunks, 2,603 blocks and
64,335 words. Each branch starts at 9552, advances by the actual block
lengths, and finalizes at the last learned row. The words' computational
consistency was checked separately during preparation; this review binds
those candidate data to the actual Lean sources. It does not turn that
calculation into a proof. The selected overlap policy is the original
Copy33 conversion for indices 60, 63 and 905.

The root is byte-identical to the frozen interface candidate
`d66558e71296fd77431bedc7f1b2b0fe530d6e45db8ff477762757181360444d`.
Its original H1–H4 and main tail are unchanged from the accepted conditional
R2. All original mathematical, solver, certificate and assembly authors
retain their credits.

## Actual unchanged Python lint

`run_static_lint.py` executed the real upstream linter for each of the 52
files, with no patching, fabricated registry entry or native Lean process:

```sh
python3 -I tools/lint.py reductions/<actual-file>.lean data/catalog.json
python3 -I tools/lint.py proofs/<actual-file>.lean data/catalog.json
```

The exact paths and commands appear individually in `lint-receipt.json`.
All 52 subprocesses exited 0 and reported `ok: true`, no errors, and the
expected file, problem id, type, imported parent, target and theorem. Each
reduction also has the expected canonical module name. Proof declarations
are literally `theorem OMA.solution`; reductions expose the correctly
namespaced `main`.

Tools and registry inputs are pinned to upstream commit
`294197a77e1bd430e6339830195952a35973009b`. The unchanged linter's Git blob
is `1de1860775096b64aa201a05483e73a5b8309d61`, SHA256
`177a1cef5ed2f5dee19bd66cac0d1c0d11e73b1f4c05aa939248cfd7462f9d0f`.
All six canonical ancestors and all five genuine registry inputs were
authenticated by byte count, SHA256 and Git blob. The registry files came
from the previously authenticated stock ZIP, SHA256
`c92dd68c317f3701012cbbe5b191c969d26b18f8de9a25601247b20f580721ab`.
The archived member paths and all identities are retained in the receipt.

Candidate, ancestor and tool files were read-only hardlinks in the owned
isolated `lint-root`; their bytes were rechecked after linting. The five
temporary registry copies were deleted only after their final identity
checks. The original ZIP and the frozen prototype materials were unchanged.

## Evidence and reproduction

Keep these files together:

- `source-review.json`, `audit_sources.py`, and the raw
  `source-review.stdout` / `source-review.stderr`.
- `lint-receipt.json`, `lint-inputs.json`, `run_static_lint.py`, the raw
  `lint-run.stdout` / `lint-run.stderr`, and `lint-raw.tar.gz`, which preserves
  all 104 unedited files in `lint-raw/` with their original relative paths.
- This README and `review-files.json`, the compact evidence inventory.

The staging hardlinks in `lint-root/` are not extra deliverables; their
contents are already present in the frozen candidate or immutable upstream
sources. Do not copy them into the review commit.

For a compact commit, include the eleven ordinary evidence files listed in
`review-files.json`'s `compact_commit_files` plus the inventory itself. The
raw log directory is retained locally and archived once; its individual
members need not also be committed. Extract the raw pack with
`tar -xzf lint-raw.tar.gz` before following a receipt's relative log links.

Re-run the source review from the workspace with:

```sh
python e107-canonical-l8f5/packet-review/audit_sources.py
```

The lint runner intentionally requires a fresh staging directory so it
cannot overwrite prior evidence. To reproduce lint, put an unchanged copy
of `run_static_lint.py` into a new sibling directory beneath
`e107-canonical-l8f5/`, retain the exact frozen candidates and source ZIP,
and execute it there. It constructs its own isolated root, authenticates
every input, runs the same 52 commands, and saves fresh receipts.

All source and Python-lint checks are complete. Genuine Lean compilation of
every declaration and computational equality, independent kernel/axiom
checking, the unchanged stock gate, and upstream acceptance remain
separate required steps.
