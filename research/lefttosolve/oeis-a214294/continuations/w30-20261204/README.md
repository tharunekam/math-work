# OEIS A214294: resume the unrestricted side-33 disproof route

The root theorem claims `a(n) = (n² - 12) / 5` for every `n ≥ 17`. At side 33 this is 215. A proof that every legal packing has at most 214 tiles would refute the whole registered theorem. A 215-tile witness would refute this attempted finite exclusion and must be recorded rather than suppressed.

## Exact continuation

This continuation resumes W03 commit `cca9aa9d375a525ff328352cd354278e44b1c695` and W10 source commit `baff14066af3401d231f9ac785a589d1e6b4abf1`. It preserves the previous work and attribution. The operations claim is generation 2; `OWNERSHIP.json` records the fresh filing and desk observations. The worker branch is `research/math-fleet/w30`.

## Remaining mathematics

The physical partition has four 16×16 corners, four half-cross segments and one center cell. Four established corner lower bounds require at least two holes in each corner. A hypothetical 215-tile packing has exactly 14 holes. Prior enumeration records 156 minimum-cap-five, 43 minimum-cap-six and two minimum-cap-seven budget orbits. These are geometric symmetry representatives of hole budgets, not an imposed symmetry of the tile packing. Prior labels and solver outcomes are hypotheses for an independent certificate audit.

The independent replay now confirms eight cap/seam certificates only. Missing terminal obligations include all required lower extensions of 402 five-hole cap signatures, all 43 minimum-cap-six orbits, sixteen q2552 corner signatures, and q3443. Earlier diagnostic UNSAT results are not credited as complete terminal certificates. See the exact audit report and receipt. Saved cap and seam certificates alone are not a whole-board disproof. The earlier Lean handoff concerns side 35 and cannot be relabeled as a checked side-33 bridge.

`formal/DisproofBridge.lean` preserves the exact registered definitions and states the elementary implication from `a 33 ≤ 214` to the negation of the registered universal formula. Its three conditional helper theorems compiled with Lean 4.33.1, strict warnings and only the standard allowed axioms in run 47404202990; the exact artifact and raw command receipts are preserved under verification/lean-bridge-47404202990. There is no completed root proof or official checker acceptance.

## Verification and delivery

Use immutable source packets and hashes, regenerate formulas from the full legal placements, and retain SAT witnesses or complete UNSAT certificates and checker logs. Verify any added geometry cut independently. Build the exact Lean proof with only the standard allowed axioms, run the unchanged official checker, repeat filing-priority checks, then submit through the existing publisher or a clean canonical-base batch branch. Record completion only from actual canonical acceptance.

The ephemeral local workspace is unavailable. Exact artifacts are kept on this branch; computation will run in an isolated hosted job with inputs and output receipts pinned. No other worker branch is modified.
