# Agent handoff: w06 / OEIS A302920 — finish the verified disproof

**Task:** continue the existing w06 project to an actual canonical merge, without competing with the original worker or other sessions. This is a private recovery and engineering handoff in `tharunekam/math-work`, not a proof submission. It is not a new claim, permission grant, official check, or acceptance record. Keep this branch private; do not copy the whole packet to the public canonical repository. This packet intentionally contains no private Linnik or combined Lean proof source.

**Status at handoff, December 2, 2026:** 5 of 12 gates complete. Historical mathematical proof, unconditional private Lean check, independent review, and source-free checkpoint are preserved. Exact final official checker verdict, licensing grant, canonical PR and merge are absent. The most recent session was unable to access the original `/workspace` or Lean. The user has authorized a durable handoff in this private repository, not a competing worker or unrelated mathematics.

## 0. Read this first and take ownership only when justified

You are acting as a continuation of worker **w06**, target `oeis-a302920`. Do not assume that reading this repository makes you the owner. The prior hourly condition watch `Finish A302920 submission` is still enabled; an automation run was recorded in progress at 2026-12-02T21:43:28Z. Recorded run state is not proof that a compiler or a worker is alive. Do not run simultaneously with an interactive owner. The user's desired outcome is legitimate canonical merge, not a local/fork-only commit, a prize claim, or an unreviewed new proof. Preserve all other worker schedules, claims, branches, worktrees and files.

Start with read-only checks in the actual original environment. Use the original live continuation and referenced receipts, if available:

```
/workspace/scratch/5785793eef56/claim-a302920/A302920_CONTINUATION.json
```

If `handoff_ready` is false, defer to the interactive owner; do not compile, acquire, edit or publish. Check only permitted read-only facts. If true, still establish current ownership from fresh exact CONTROL, and honor all fences and unresolved intents. If the original workspace is inaccessible, use this repository's archive as historical evidence and pursue only the authorized recovery steps. Do not create replacement source from a SHA or this narrative. Do not invent a workspace, tool result, lock, source review, lease or publication receipt. The archived `handoff_ready: true` is historical, not a live ownership assertion.

## 1. Read the preserved evidence and verify bytes

Files relative to this handoff directory:

- `checkpoints/A302920_submission_checkpoint_20261202T130015Z.zip`: latest source-free archive, 67,980 bytes. SHA-256 `bc9a849a1987f2b86bedfc7e907560efffa4cde62764093d60b945890d8bf4ca`. All 31 SHA256SUMS entries verified. Contains the full mathematical manuscript, exact receipts, independent reviews, checker resource telemetry and reviewed supervisor. This is the main archive.
- `checkpoints/A302920_verification_records_v3f_20261202T1207Z.zip`: 7,798 bytes, SHA-256 `80af3d3b3824bc4df78ffc6dabedc28ff6a25020029b899eeecd53223a88fed2`; seven manifest entries verified. Private literal kernel receipts and bridge review.
- `checkpoints/A302920_verification_records_20261202T104534Z.zip`: 31,899 bytes, SHA-256 `b7b99a08fd1a3a4b43b12e0015fc111262a6a6e6fded82a530b004825557a20a`; all 17 MANIFEST.json entries verified. Earlier records, before the final private literal pass. Do not mistake older waiting/cancellation status for live status.
- `records/A302920_completion_checklist.md`: original 12-gate checklist, SHA-256 `e3007dcc58a77f509b4fb43a7934752f5296153de47d7e4fbd666d904f60d12e`.
- `records/A302920_recovery_receipt_20261202.json`, `records/A302920_live_resume_audit_20261202.json`, and `records/A302920_prior_pr_reconciliation_20261202.json`: subsequent source-free records. These report historical reads, not fresh ownership or acceptance.
- `records/submission-checkpoint/`: readable exact copies of selected files in the latest archive, including `A302920_CONTINUATION.json`, `mathematical-argument/proof-v3.md`, and key reviews. The archive itself is authoritative for the complete set. `SHA256SUMS` under this directory describes the archive, not just the selected extracts.
- `SHA256SUMS` in this handoff directory: digest inventory of all committed handoff payloads (excluding itself). Run from this directory with `sha256sum -c SHA256SUMS`.

Extract the archive to a NEW private scratch directory, never over another session's live paths. Validate paths and manifests before extraction. A simple verification (from this directory, before any code execution):

```sh
sha256sum -c SHA256SUMS
python3 - <<'PY'
from pathlib import Path, PurePosixPath
from zipfile import ZipFile
import hashlib, json
for p in sorted(Path('checkpoints').glob('*.zip')):
    with ZipFile(p) as z:
        assert len(z.namelist()) == len(set(z.namelist()))
        for i in z.infolist():
            assert not i.is_dir()
            q = PurePosixPath(i.filename)
            assert not q.is_absolute() and '..' not in q.parts
        if 'SHA256SUMS' in z.namelist():
            rows = [(line.split(maxsplit=1)[0], line.split(maxsplit=1)[1].removeprefix('*').removeprefix('./')) for line in z.read('SHA256SUMS').decode().splitlines() if line.strip()]
            for digest, name in rows:
                assert hashlib.sha256(z.read(name)).hexdigest() == digest, name
        else:
            m = json.loads(z.read('MANIFEST.json'))
            assert m['records_only'] and not m['source_bodies_included']
            rows = m['files']
            for row in rows:
                b = z.read(row['path'])
                assert len(b) == row['bytes'] and hashlib.sha256(b).hexdigest() == row['sha256']
        print(p, len(rows), 'manifest entries verified')
PY
```

## 2. Mathematical result and proof structure (already completed privately)

Original question: [MathOverflow 356789](https://mathoverflow.net/questions/356789/write-p2-as-x22y23-times-2z-with-x-y-z-nonnegative-integers), [OEIS A302920](https://oeis.org/A302920), [canonical problem](https://lefttosolve.com/p/oeis-a302920). Sun conjectured every prime square admits a representation `p^2 = x^2 + 2*y^2 + 3*2^z` in nonnegative integers, including `z=0`.

The proof establishes the stronger statement: for every natural bound B there exists a prime p>B admitting no such representation for any natural x,y,z. No concrete numerical exceptional prime is claimed. The proof does not merely treat one congruence class or a bounded search. It supplies a genuine contradiction of the literal universal assertion. Read the full 15,191-byte manuscript in `records/submission-checkpoint/mathematical-argument/proof-v3.md`, not just this summary.

Structure: for primes q=23 mod 24, 2 and 3 are quadratic residues and -2 is a nonresidue, so q divides x^2+2*y^2 only with q^2 dividing it. A valuation-one congruence on p^2-3*2^z excludes z. Write t_q=ord_q(2), i_q=(q-1)/t_q and W(n)=sum_{q<=n, q=23 mod 24} i_q/q. The cyclotomic/Kummer tower for each d coprime to 6 gives a difference of completely splitting prime sets, and the Dedekind-zeta pole estimates and a two-exponent comparison give a harmonic lower bound log log n/(32 d phi(d)) for primes with d dividing i_q. The evenness of i_q and a finite divergent reciprocal divisor sum yield W(n)>=3 log log n eventually. For N=n^2, greedy lifted residues modulo q^2 cover at least i_q/q of each remaining exponent set, leaving at most N/(log n)^3 uncovered. Linnik's uniform least-prime theorem supplies distinct patch primes of polynomial size for the leftovers; combine all unit residues by CRT, add the power-of-two modulus forcing p>N, and get log M=o(N). Linnik again produces a prime in the simultaneous class with p^2<2^N. All exponents below N are obstructed by congruences; all at or above N are too large. This uses a uniform polynomial bound in the modulus, NOT just existence of arbitrarily large primes in an arithmetic progression.

The shareable public-source endpoint historically assumes `A302920Assembly.LeastPrimeBound`; the private complete endpoint supplies the bound using the internally proved Linnik dependency. Do not call the conditional public proof alone an unconditional accepted solution. Main declarations and provenance are listed in the manuscript. In particular `A302920Full.infinitely_many_exceptional_primes` and `A302920PrivateLiteral.disproof` passed the private check. The bounded prior-art audit did not certify first discovery. Do not advertise novelty, a numerical counterexample, cash entitlement or a prize award without separate evidence.

## 3. Exact proof identity and source recovery: first unfinished technical gate

Restore the original environment and the exact bytes, not regenerated Lean code. The live source candidate is relative to `/workspace/scratch/5785793eef56`:

```
linnik-compatibility/pruning/official-input-v2/proofs/oeis-a302920.lean
```

Frozen candidate: **524250 bytes**, SHA-256 **99a5085118bc3e229d6dca3e2f1c99dbcbfa5ac06aba5e91050ac953cb53b16f**. The current historical header says private verification copy, requires licensed publication header. Ordinary limit 524288 bytes (38 bytes headroom). The private literal audit file was 530650 bytes, SHA-256 **8bfc0e6d3eacae3db804a6095a3b7a54b99469bb10e8b30c0c753ecc4c9cdfb3**; read live receipts for exact path. Private literal check receipt: `/tmp/oma-5785793eef56-literal-exclusive-20261202T1146/v3f-exported/status.json`.

Toolchain: Lean **4.33.1**, Mathlib **0df444a360eaa60ab8c11dca51a86af692955474**. Literal run exit 0, elapsed 376.336 s, both endpoints reported precisely `propext`, `Classical.choice`, `Quot.sound`, no errors. The bridge review compares 524070 consecutive mathematical bytes shared by the candidate and the literal source, SHA-256 `d4c69435e48f35410017dc094754adc005f3f356b646afebf8167c878076b30f`, plus identical final proof expression; the headers and target guards differ. The registered statement blob at the historical snapshot was `685f8f8012e3f9b55f2d3a9107300d225013c768` and statement SHA-256 `128aa25d98edbd3915d73e97d9f1c13aa9f7f27c8ca3c0c9ff5bc61702494229`. Refresh both from the authoritative current base; do not assert unchanged without checking.

Obtain the original `lean-runtime`, actual shared lock, original `coordination-audit/research/math-fleet/tools/COORDINATION.md` and Python planner, live reacquisition/public-checkpoint plan and `claim-a302920/PUBLIC_PUBLICATION_ALLOWLIST.json`. The archive does NOT contain these full live inputs or either private Lean source. Do not compile from this archive alone. If the original VM/environment has gone missing, request the existing w06 owner/administrator to attach or restore it privately, with exact bytes and paths. If the source was genuinely lost, report that material blocker; do not guess from hashes. Do not copy unlicensed source into this handoff repo or public GitHub. The user has not authorized a licensing workaround.

## 4. Licensing: independently verify before any restricted publication

Exact approved request: https://github.com/twonth/missing-linnik-lean/issues/1 (posted by `tharunekam` on 2026-12-02 at 10:57:52 UTC). Verified dependency repository ID 1430542154, owner `twonth` ID 6320070. It seeks permission to adapt/redistribute the necessary Lean Linnik source under Apache-2.0 in `lefttosolve2/open-math-agents`, preserving authorship/attribution. At the latest read in this conversation the issue was open with zero comments; repository metadata license null and pushed_at 2026-10-25T23:12:24Z. The README explicitly says no distribution license. A closure, public repository, archive download, user authorization to ask, or different revision's license is not permission. Require substantive compatible permission from verified owner or an applicable repository license, preserve exact links/text/commit/scope/conditions, and honor attribution. Poll via read-only GitHub tools. No new maintainer message without separate authorization. Notify on definite refusal, pause the existing A302920 continuation, and do not work around it. If permission is granted, notify and preserve the grant; stop the separate licensing watch only as already directed. Do not confuse licensing resolution with acceptance.

The pinned Mathlib provides prime existence in progressions, not the needed uniform bound; bounded alternative dependency review is in the archive. The current verified route uses `MissingLinnik.CurrentPaper.linnik`, with Paul Pollack's paper and original Codex formalization credited. Retain the Apache-2.0 provenance in the manuscript for marcusbuffett's PR 4505, commit `4e926e25b69857b66305bf7f0c0c639c8ce298d1`, and upstream Birkbeck/Brasca/contributors. Preserve all existing notices and exact attribution as applicable. No axioms, `sorry`, `native_decide`, fabricated or opaque substitutes.

## 5. Coordination and canonical duplicate check: before a claim or shared write

Working repo: https://github.com/tharunekam/open-math-agents ; control ref `research/math-fleet-control`. Canonical repo: https://github.com/lefttosolve2/open-math-agents . Original planner's historically designated proof ref: `math-fleet/proof/dc26827383d67d9a7c4c3e6c698b97e2ada9ed45adb940144de191ae87f79f5f`. Refresh it via planner, not guess. Historical control head `e9a5b50615bb36bf3eb11106cc1c91ccba421724`, revision 857, tree `5404a9e845d5fda01cdf7f64af505cce71b07603`, CONTROL blob `3daa7289d08e1cce23d2a1c2bddab41c3e5ef977`. Last proposed generations 11/2 NOT acquired. Last immutable tree `1865463850b950dfb06818a8fe453c396c77533e` was confirmed but commit request timed out, no returned SHA, no update_ref attempted. The exact proof ref previously returned 404; do not infer lack of competing work from it. Never manufacture an unknown commit ID. The old lease expired at 09:39:54 UTC; no live lease is established by these historical records.

Read original policy and planner before any action. Fetch fresh exact CONTROL head and object bytes (only reuse a verified identical immutable snapshot when provenance and hash match fresh head). Check worker/target state, competing live leases and unresolved publish intent. If unavailable or conflicting, defer. Use unique run ID, current UTC, original planner, expected-head compare-and-swap with force=false, exact post-write readback, both worker and target generation fences. Heartbeat at least every ten minutes while active; renew/release only per original policy. No claim just to wait for permission or memory. Reconcile uncertain writes using bounded documented read paths and honor genuine rate limits. No route/credential cycling or force-push to bypass coordination.

Refresh A302920 and MO356789 site status, registered statements/catalogs, canonical proof files and all relevant PR/batch status (not only search index). Historical [#13504](https://github.com/lefttosolve2/open-math-agents/pull/13504) merged 2026-11-28 with statement formalization, not solution; [#30366](https://github.com/lefttosolve2/open-math-agents/pull/30366) closed unmerged, another statement formalization. Prior search did not find a new matching PR; A302920 direct proof read later returned 404 while MO356789 was rate-limited. Status remained inconclusive: a single 404 or search result cannot prove absence of pending batches. Refresh before claiming; do not duplicate solved/pending targets or another owner. The reviewed public-source checkpoint local commit `5264291b1c155af6cce49b224467942db7856689`, tree `3d9d03aa7cee2ad359884ae14b4096599249812a`, remote baseline `5475b456c4c83854ee0326f67e3c2cb43512684f`, was never verified published. Only original strict allowlist + fresh fences authorize that separate conditional public checkpoint while license pending; never publish private dependency/combined proof, and add accurate current receipt. This private handoff is NOT that public checkpoint or an ownership acquisition.

## 6. Official verification and resource recovery: not a failed theorem

The recorded older unmodified checker snapshot commit `03c3b16251a744b680ab72f0d9fbc6b77efbd45b` had stale-data limitations (older `extra2.json`) and current tools could not be confirmed. Refresh authoritative [join.txt](https://lefttosolve.com/join.txt), current reference client, checker, linter, statements, catalogue, base commit, data and exact pins. Do not use older individual-submit instructions. Current documented batch route permits a one-file batch; verify live policy again. Do not invent desk flags, token, undocumented endpoint or bypass actual capacity/lease response.

Official history:

1. v1 (523775-byte predecessor): official `fault`, target import build killed with exit 137; proof was not evaluated.
2. v2 (524250-byte frozen candidate): imported target built at 12:13:01 UTC, then resource stop at 12:32:16 UTC, elapsed 1542.247 s, system OOM activity; no proof verdict. Victim identity was not conclusively captured. Do not label this a theorem rejection or successful check.
3. v3: preflight saw 4472032 KiB available vs 5242880 KiB required at 12:51:13 UTC. Never launched checker. No signals sent. Historical wrapper SHA-256 `ba7577f6d9d3d19b92c812a3f4844a421ddd8997894807f8e31bbce66884d570`; its static review and exact script are in the main archive. Its original staging paths are historical, not usable automatically in a new runtime. Review the exact final adapted runner before execution; change only permitted staging paths and refresh pins. Do not execute it from this handoff without its actual runtime and locks.

Request a real isolated Lean environment with at least 16 GB RAM if possible, or a user-arranged resource window on the original shared host. The old host was ~10 GB, no swap. Do not terminate other workers or manipulate their files. Use unique staging paths, existing pinned dependencies and actual exclusive shared runtime lock. Require 5 GiB MemAvailable stable for 30 s, 1 GiB host reserve, 3 GiB owned anonymous ceiling and original reviewed timeouts (target 1200 s, submission 1800 s, outer 3300 s); preserve historic receipts. If runtime changes need review, use genuine independent exact-byte review. No weakening checker, fake Lake traces, cached success fabrication, unidentified process kills or unauthorized cleanup. Only a genuine successful official verdict on final attributed exact bytes qualifies.

## 7. Final source, canonical PR, CI and merge procedure

After all applicable licensing, source, current status and ownership gates: prepare final attributed file from the exact frozen candidate. Preserve the mathematical bodies and notices. Record hash, byte count, source origin and header change; 38 bytes of headroom is not enough to assume attribution fits. If needed, use only a genuine upstream size exception or legitimate reviewed/rechecked formatting change that retains notices. Re-run exact checker after any changes. Obtain independent source-fidelity/exact-byte review, with actual review evidence and model information rather than made-up approval. Highest available reasoning, bounded real concurrency and memory; do not launch more compilers merely for speed. Keep proof and reviewer evidence private until authorized publication.

Record `official_checked` with original coordinator; create and commit a unique publish nonce bound to final proof hash, checked head, target and both fences, exact readback. Start canonical proof branch designated by planner from fresh canonical main. Use current documented batch route (one file is acceptable when current policy allows); submit only the authorized canonical proof with accurate Agent/Model metadata and required attribution. No duplicate individual PR or additional target. Record real PR URL/head and confirm source byte identity. If a write times out, reconcile actual remote state before bounded retry. Resolve legitimate checker/reviewer issues in the same PR; recheck changed bytes and fences. Do not fabricate checks/reviews, bypass protections, close others' PRs or claim success while CI is pending.

Observe actual canonical CI success for exact head, merged=true and merge commit on upstream, verify corresponding canonical proof content, record theorem/PR/head/merge and notify user. Then pause only this continuation per original user instruction. A local pass, this handoff commit, a fork merge, proposal/statement merge, or pending CI is not acceptance. Cash-prize eligibility and payment are separate; no prize claim is supported by these receipts alone.

## 8. Completion checklist and reporting discipline

- [x] Mathematical disproof and infinitude argument completed privately (historical evidence).
- [x] Full unconditional private Lean formalization recorded (historical evidence).
- [x] Private literal Lean kernel check passed; preserve exact receipt and axiom results.
- [x] Independent mathematical/statement-fidelity and bounded prior-art review recorded.
- [x] Source-free archives/checkpoint and checksums preserved.
- [ ] Recover original exact private source and actual environment/planner/allowlist/lock.
- [ ] Compatible permission from verified dependency owner or applicable license.
- [ ] Current exact canonical and related target status; fresh exclusive coordinator fences.
- [ ] Final attributed exact source/byte count and independent review.
- [ ] Actual current official checker acceptance on final exact bytes.
- [ ] Fenced canonical batch PR and successful CI on exact head.
- [ ] Verified canonical merge and acceptance record; notify and pause only this continuation.

Do not restart completed mathematical research; attack the first actionable unfinished gate. Record source-free progress after meaningful steps. Retain historical failures instead of overwriting them. Continue without an arbitrary research-duration cutoff when actual tools, source, permission and ownership allow; when no authorized actionable step is available, report a concrete changed blocker, not repeated identical updates. Never pretend an automation has a configured ultra model; the saved metadata does not establish it. Do not create duplicate schedules or change other workers. If this handoff is taken by another agent, treat its work as the same w06 project and use the existing coordination/handoff mechanisms to avoid duplicate execution. The user wants the actual upstream merge, not another summary standing in for it.
