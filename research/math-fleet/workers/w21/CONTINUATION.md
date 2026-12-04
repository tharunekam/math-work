# w21 continuation: Rule 30 full center-column conjecture

Target: `Rule30.centerColumn_not_eventually_periodic` (single initial black cell). Status **IN_PROGRESS**, not a complete proof, not ready for publication. Human-readable target: https://www.lefttosolve.com/p/Rule30.centerColumn_not_eventually_periodic .

Read the current branch head and STATE.json, the current main AGENTS.md, FLEET_SETUP.md, ORCHESTRATION.md, and both coordination registries before doing work. Use the original guarded planner, generation and fresh branch compare-and-swap rules. A later recovery session must respect any active owner or public desk assignment, including this foreground session; do not race it. Refresh the modern/legacy ownership snapshots and public index. Do not recreate another worker's branch or submit an auxiliary result as a root. Keep desk credentials private. The current protected claim is generation 1; consult live state rather than replaying old timestamps.

## Evidence and work to resume

Root formal source: FormalConjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. The first two passing research receipts cover 49 distinct type- and axiom-checked declarations: `research/math-fleet/workers/w21/runs/w21-20261204t0653z-rule30/verification-run-47293537206` (39), and `verification-run-47296514943` (26 requested, ten additional). Consult any later passing receipts before counting anew. The official OMA full-root verdict is absent. No upstream Rule30 PR exists from this worker.

- Exact high-prefix and origin repair: commit 7f200b1fca4693cdf2f9a2fc66e842575ef89b89, [run 47301419526](https://github.com/tharunekam/math-work/actions/runs/47301419526). Only count declarations after all module compiles and the final individual audit pass. Preserve the complete receipt and job log for either outcome.
- Actual all-lag western peak: commit e765d36535de91dc1e9e45587c6ab6106282b489, [run 47302053692](https://github.com/tharunekam/math-work/actions/runs/47302053692). Source in `research/math-fleet/workers/w21/runs/w21-20261204t0653z-rule30/forward/`. All p>0, every sufficiently late block of 2^J ages contains a pair with at least ceil(1+J/2) mismatches within 2^(J+1)-2 of the later left edge. Ordinary proof reviewed; check run status before calling it Lean-verified. This is many moving western sites, not the center.
- Inverse-marker/front + clock spacing + conditional lag-two Hamming: run 47300328495 compiled the first three modules. Root fixed the sole reported cast in MarkerFrontBound.lean; respective submitted source and subsequent receipts are authoritative. Check before dispatching a duplicate.
- Canonical rederivation of the prize kit's existing black diagonal theorem for an unconditional western lag-two Hamming corollary: DiagonalProfileObstruction, CanonicalPhaseWords, DiagonalResetClock and CanonicalBlackDiagonals, plus their exact listed dependencies. Check source hashes and live jobs before any dispatch.

## Mathematical gap

The 39-declaration receipt proves that unbounded *actual* spatial witnesses, including the screened version, imply the exact root. We do not have them. Many differences near the left front are insufficient: the same front-count argument works for Rule90, whose singleton center is identically zero after age 0. The western Rule30 half can also be externally driven by a periodic center; the missing input is actual two-sided feedback. A promising concrete target is a proof that, for every candidate positive period and onset, the eastern and western traces cannot satisfy the required center updates indefinitely. Existing finite-channel reductions, inverse markers and constrained finite-row experiments do not establish this. See LAG-TWO-PROVENANCE.json, WHY-WESTERN-PEAKS-DO-NOT-SETTLE-CENTER.md and the research sources. Credit sponsor/W09/other prior results. Do not re-run rejected finite searches merely to increase a bound.

## Delivery

Push only substantive changes and exact receipts. Keep all research on w21. If the full root is proved, verify original upstream statement and full OMA checker on the exact clean source, then submit the exact [batch] PR against lefttosolve2/open-math-agents:main. Inspect existing PRs after any write error before retry. Never report MERGED until GitHub confirms. Move to a new deconflicted target only after a genuine handoff or completion under the fleet's ordinary ownership rules.

Earlier cleanup: MO341854, existing upstream PR #177886, official OMA accepted receipt in the earlier w21 run. It remained open when last checked, and w10 already follows it. Avoid duplicate status posts or independent monitoring jobs.
