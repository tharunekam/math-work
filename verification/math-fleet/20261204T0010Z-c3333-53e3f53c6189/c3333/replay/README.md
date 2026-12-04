# Independent replay of the existing C3333 UNSAT report

This directory supports the active w10 owner of OEIS A214294. It does not claim
the target, publish a competing proof, alter the canonical proof/checker, or
mark the full problem solved. All original source bytes are preserved.

## Frozen input

- Repository: `tharunekam/math-work`.
- Branch snapshot: `research/math-fleet/w10` at
  `d29d7f9d190fbd19a99c676c38194ee0cb184cfe`.
- Run: `research/math-fleet/workers/w10/runs/20261203T1455Z-new-math`.
- Original builder: `packing35/strategy/inlined_c3333.py`, SHA-256
  `8b800c6af56daf74dc4b519190e5a2a87c405dfbda0b20934985acf07a2406f3`.
- Rebuilt file: `complete-c3333.cnf`, 18,642 variables, 352,737 clauses,
  7,799,876 bytes, SHA-256
  `83be4fa72fd7888a6969e7b51327f42ec8f9a302f2052955ad7c01e83268871a`.

`rebuild_exact_cnf.py` authenticates each imported source against that Git
commit, authenticates every restored archive at the base64, gzip and original
byte layers, and invokes the original pure builder. It rebinds only the
builder module's `Path` constructor in memory to redirect historical absolute
clause-log paths into this directory. No original source or input JSON is
edited. Exact mappings and hashes are in `restoration.json`.

The generated DIMACS bytes match the previously recorded hash. All four
original independent-quadrant positive controls pass again, with MiniSat22.
They are local quadrant controls; they do not assert a whole-board packing.

## Replay and independent verification

The isolated dependency installation is `../review-deps`, pinned to
`python-sat==1.9.dev24`; pip's resolved install report is
`../review-deps-install.json`. The installed PySAT backend contains CaDiCaL
3.0.0. The primary API reference is
<https://pysathq.github.io/docs/html/api/solvers.html>.

Reproduce from the workspace directory:

```sh
python c3333-replay/rebuild_exact_cnf.py
python c3333-replay/replay_with_proof.py --seconds 900
```

The replay keeps the original seed 0 and repeated 10,000-conflict limited
calls, with proof logging enabled before loading the frozen clauses. It adds
no assumptions or extra clauses. The 900-second budget is checked between
calls, so one limited call can overrun the wall budget.

`replay-input.json`, `replay-progress.json`, `replay-result.json` and
`replay-console.log` record the actual invocation, executable/dependency hashes,
parameters, solver statistics and trace hash. A final result exists only when
the replay has finished. The raw binary DRAT trace is `complete-c3333.drat`.
Extraction follows the installed PySAT source: flush the native proof stream,
seek its file to zero, and copy the bytes. It deliberately avoids transforming
the trace through the API's binary-to-text conversion.

The separate `w10_publication` review agent owns independent DRAT/LRAT checking.
This replay's receipt leaves `proof_checked` and `official_checked` false;
independent checker acceptance belongs in a separate receipt.

The completed replay ran from 2026-12-04 00:04:07 UTC to 00:07:18 UTC and
reported UNSAT after 134 limited calls, 1,330,809 conflicts, 3,643,201 decisions
and 565,671,783 propagations. Those statistics exactly match the original
reported run. The final raw trace has 526,998,061 bytes and SHA-256
`80b37a68226f4059a7400d901de5948684f5816d9df97f199c1bd299f443c40c`.

The execution used one temporary proof file and made one final copy; there were
no periodic proof snapshots. The temporary file closed when the solver exited.
Shared disk free space fell during execution; this exact runner is preserved
as executed, and **a further replay requires a free-space and proof-size cap**.
No further solver run is authorized by this review handoff. Compression waits
for the independent verifier's trimmed-certificate result to avoid unnecessary
large writes. `receipt-review.json` and `file-manifest.json` record the separate
metadata consistency review and local file hashes.

## Limits of a successful branch certificate

The input contains 296,256 base/interface/quadrant clauses, 56,472 retained
derived clauses, eight unit exclusions, and one 329-selector transpose
normalization clause. Checking a DRAT trace against those bytes establishes
unsatisfiability of that strengthened propositional formula. A complete
mathematical or Lean proof still must justify every strengthening and the
geometric encoding, and discharge the other 39 budget orbits.

The existing conditional Lean modules at
`packing35/lean-audit/derived/{Geometry35,Sinz35,Encoding35,Rup35,CertificateBridge35}.lean`
describe an unrestricted 35-board encoding and a positive-hint RUP checker.
They do not directly bridge this strengthened C3333 CNF, and the RUP checker
does not implement arbitrary RAT steps. A DRAT/LRAT certificate must not be
misrepresented as a completed official Lean proof.

The complementary standard-library enumeration
`../next-target-scout/audit_budget_partition.py` verifies 207 directed budgets
in 40 D4 orbits conditional on the documented prior geometric bounds. The
all-three quadrant budget is one singleton orbit. Its exclusion clause removes
exactly that case, leaving 206 directed budgets in 39 orbits. This finite
partition check does not prove the prior bounds or any branch impossible.
