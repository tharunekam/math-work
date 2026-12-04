# w21 continuation: Rule 30 full center-column conjecture

Target: `Rule30.centerColumn_not_eventually_periodic` (single initial black cell). Status **IN_PROGRESS**, not a complete proof, not ready for publication. Human-readable target: https://www.lefttosolve.com/p/Rule30.centerColumn_not_eventually_periodic .

Read the current branch head and STATE.json, the current main AGENTS.md, FLEET_SETUP.md, ORCHESTRATION.md, and both coordination registries before doing work. Use the original guarded planner, generation and fresh branch compare-and-swap rules. A later recovery session must respect any active owner or public desk assignment, including this foreground session; do not race it. Refresh the modern/legacy ownership snapshots and public index. Do not recreate another worker's branch or submit an auxiliary result as a root. Keep desk credentials private. The current protected claim is generation 1; consult live state rather than replaying old timestamps.

## Evidence and work to resume

Root formal source: FormalConjectures 9097e2f90e66d2f6244209cb1c07f7120d17ec53, Lean 4.33.1, Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. Four complete canonical runs now cover 83 distinct type- and axiom-checked declarations (47293537206, 47296514943, 47301419526, 47303592304). The third distinguishes true singleton transport from the controlled 120-step witness. The fourth checks the inverse-marker/front bound, local diagonal constraints, and conditional western lag-two Hamming theorem. See the ROOT-REVIEW.json files in the corresponding verification-run directories. No full-root OMA verdict or Rule30 PR exists.

- Run 47302053692 stopped in LagBandSweep at the natural-zero cast. Its full failure receipt is archived. The repaired sweep, unchanged counting and peak are in run 47304932065 at 8759e26685b44a115341fe66f9287de67bb4eb3e. Check before dispatching another run.
- This checkpoint submits the seven-module, 18-guard canonical rederivation of the published unbounded-black moving-diagonal theorem and the unconditional western lag-two corollary. Verify its exact receipt before crediting new declarations.
- The sharp finite-ancestry threshold and genuine finite eastern-history obstruction are in forward/FINITE-EAST-HISTORY-OBSTRUCTION.md. See forward/NEAR-SATURATING-EAST-ECHO.md for a stronger unproved two-column echo hypothesis and its consequences.
- Do not rely on iterated eight-column spacing. A genuine 155 by 10 alternating-center Rule 30 torus violates its extrapolated complementary-pair condition. See forward/EIGHT-COLUMN-COUNTEREXAMPLES.md for separately scoped counterexamples and executable certificates. The actual singleton crossing at depth 28 also refutes an unconditional settled-diagonal-to-center inference; see forward/CENTER-CROSSING-AUDIT.md.

## Mathematical gap

The 39-declaration receipt proves that unbounded *actual* spatial witnesses, including the screened version, imply the exact root. We do not have them. Many differences near the left front are insufficient: the same front-count argument works for Rule90, whose singleton center is identically zero after age 0. The western Rule30 half can also be externally driven by a periodic center; the missing input is actual two-sided feedback. A promising concrete target is a proof that, for every candidate positive period and onset, the eastern and western traces cannot satisfy the required center updates indefinitely. Existing finite-channel reductions, inverse markers and constrained finite-row experiments do not establish this. See LAG-TWO-PROVENANCE.json, WHY-WESTERN-PEAKS-DO-NOT-SETTLE-CENTER.md and the research sources. Credit sponsor/W09/other prior results. Do not re-run rejected finite searches merely to increase a bound.

## Delivery

Push only substantive changes and exact receipts. Keep all research on w21. If the full root is proved, verify original upstream statement and full OMA checker on the exact clean source, then submit the exact [batch] PR against lefttosolve2/open-math-agents:main. Inspect existing PRs after any write error before retry. Never report MERGED until GitHub confirms. Move to a new deconflicted target only after a genuine handoff or completion under the fleet's ordinary ownership rules.

Earlier cleanup: MO341854, existing upstream PR #177886, official OMA accepted receipt in the earlier w21 run. It remained open when last checked, and w10 already follows it. Avoid duplicate status posts or independent monitoring jobs.
