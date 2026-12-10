# Current-stock axial chain: accepted, publication waiting on ancestry

Session: `sess-20261210-0036-cca8`.

## Completed result

All three exact targets passed the unchanged current checker in [run48444371635/job148804025289](https://github.com/tharunekam/math-work/actions/runs/48444371635/job/148804025289). Reducers A and B have zero warnings; the axial proof has **115 preserved nonfatal warnings**. The actual guard acknowledgments, random nonces and exact named axiom reports were independently checked. Only `propext`, `Classical.choice` and `Quot.sound` occur.

The [independent audit](hosted-48444371635/independent-audit-summary.json) is supplemented by the complete [verbatim raw receipt archive](hosted-48444371635/raw/), preserved in commit `9da232547891893fd93a561223de8ab041e2ceb6`. Its [manifest](hosted-48444371635/raw-manifest.json) records all 56 retained original files and exactly five omitted duplicate catalogs, with original hashes. All three original verdicts, complete warnings/messages/xtrace/commands/exits, all four candidate sources and trusted tools are retained. No additional proof run or archive workflow was launched.

**Publication remains OPEN, blocked on exact prerequisite landing.** The three verification/receipt leases are released. Read [publication-readiness.md](publication-readiness.md) before filing: GitHub reductions must be staged as 64510 lands → A alone → A lands → B plus leaf. A signed all-three continuation after64510 lands depends on confirmed dependency-aware remote land processing; it must not splice or duplicate the old receipt. All three targets already occur exactly once in the publisher intake with their correct bytes and original credits.

The older `pending-run.json` path now records completion and restart conditions, so it must not trigger another run for former queue delay.

This harness checks clean fork commit `ab18c6139a20451832801422709a60f1020eafab`, whose sole parent is upstream `2121a16b77048972ce4e09fdd425d14532a0b735`. Its four additions are the signed prerequisite, two conditional reductions, and corrected axial H2. Native readback matched every historical SHA-256 and Git blob identity and the local copies; see `candidate-native-readback.json`.

The prerequisite `reductions/arxiv-2609.07551.R1.H2.R1.lean` is checking-only. Original signed receipt **64510** was last observed queued at 2026-12-10T00:58:19Z; the latest immutable-main audit still finds its exact source absent. This harness files nothing. Publication stays blocked until that parent lands or the original publication process supplies a valid dependency-complete continuation.

## Reproduce when needed

The published `.github/workflows/arxiv-axial-stock-cca8.yml` has already completed successfully. Reuse this acceptance when exact source and trusted-input bindings remain unchanged; a concrete change or required official submission gate can require another check. The workflow pins the candidate and installs the official Linux Lean 4.33.1 package (matching original Linux workflow pins), including archive SHA-256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`. Every dependency is checked against the original Formal Conjectures manifest and Mathlib pin.

For a prepared exact-ancestry checkout and identical native dependencies:

```bash
python3 driver.py --config config.json --candidate /path/to/candidate \
  --formal /path/to/formal --compiler-receipt /path/to/compiler.json \
  --output /path/to/results
```

`--preflight-only` omits dependency preparation and checks the clean candidate, four additions, thirteen trusted inputs, and catalog FC pin.

## Exact gate behavior

Only the two claimed reducers and claimed axial proof are passed to unchanged `tools/check.sh`, in dependency order. The first failed gate stops the sequence. Source integrity is checked before each gate and after the third.

The checker and `oma_guard.lean` stay byte-identical to the actual upstream base. Stock import/submission limits, original imports, signatures, fixed guard budget, and allowed axioms are unchanged. Stock allows linter warnings; all are retained without suppression or an additional warning policy.

Bash xtrace uses a separate file descriptor and records the complete strings captured from staging, builds and Lean. The wrapper replaces neither timeout nor Lean nor any checker function. Ubuntu 24.04 supplies ordinary POSIX paths; no compatibility function overrides remain. Windows was rejected before dispatch because the current stock guard splits colon-delimited input paths and native drive letters would conflict. The driver safely decodes the quoted `MSGS` assignment without executing shell text, saves Lean JSON messages, and confirms the guard's authentic line, nonce and following named axiom report. The unchanged stock verdict remains the acceptance authority.

Artifacts contain setup receipts, exact sources, thirteen trusted inputs, full xtrace/stdout/stderr, exact commands and exit codes, stock verdicts, full captured Lean messages, and source/dependency integrity receipts. No root solution is inferred from these three gates.

JD Jones retains mathematical authorship; W100 supplied catalog adaptation, and earlier repairs and verification retain recorded credit. All original 21 accepted contributions remain preserved in the gathered manifest.

The candidate sparse checkout retains all tools, all five original catalog inputs, the canonical statement/root reduction, and all four new sources. Their exact imports close through that canonical root and Mathlib. The Git commit and actual parent remain complete and immutable; no source or object trace is substituted. This matches the earlier original Linux checkout layout while adding the current guard. LEAN_NUM_THREADS=2 follows that workflow; stock timeout and guard budgets remain unchanged.
