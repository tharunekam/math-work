# Green14 gap 112 endpoint review

The w04 candidate has a type mismatch at line 4032. Applying the existing certificate to the extended coloring fixes the mismatch. Lean accepted the repaired endpoint with the catalog conclusion and the single premise `Closed initial`. The 215 terminal checks and the proof of that premise still require full verification.

```diff
-    exact force112 ext e108 e112 e217 gap finiteObstruction
+    exact force112 ext e108 e112 e217 gap (finiteObstruction ext)
```

The original `Closed initial` expands to `∀ c, NoRedTriples c → NoBlueRuns c → Compatible initial c → False`. The explicit argument `ext` supplies the particular coloring used by `force112`.

## Source identity

| Item | SHA-256 |
| --- | --- |
| Original w04 handoff, `fleet-handoffs/Green14W315Gap112.lean` | `a1c993a940d28b5bf7618d2ba599607e9d26a9bd2ff3e38eeb8965ca6b61ef89` |
| Full handoff after the single-line substitution, `Green14W315Gap112Fixed.lean` | `c64b7e7d1e01a66975503b56cc461d6c308a4ba9eb30e31f5c341dd96f64ada4` |
| Catalog reduction, `fleet-handoffs/Green14W315Gap112Target.lean` | `78fc66ee67f18397d5fc2660dba274653280d0be12f40754b22521fb2645c97a` |
| Target H1 declaration, original lines 6–15 including its trailing blank line | `1d833260c5133d23728e50cbda80d99d446945670e71d1b8704aeffb98a3602c` |

The catalog target is `Green14.W_3_15.R1.H1.R1.H2.R1.H2.R1.H1`. Its conclusion gives a positive `d : Fin 109` such that both `217 − 2d` and `217 − d` are red in the original coloring of `Fin 217`. The exact target also retains the red positions 108 and 112, the intervening blue positions, and both progression exclusions.

## Three isolated Lean runs

All three invocations used the same one-thread Lean 4.33.1 runtime, shared advisory lock, and existing Mathlib build.

| Source | Exit | Seconds | Peak child RSS, KiB | Result |
| --- | ---: | ---: | ---: | --- |
| `Gap112Foundation.lean` | 137 | 69.777 | 7,675,420 | The process was killed with an empty Lean log. The terminating declaration and the cause of the kill are undetermined. |
| `Gap112EndpointConditional.lean` | 1 | 38.247 | 6,787,444 | Lean reported the certificate argument mismatch at diagnostic line 219, corresponding to source line 4032. |
| `Gap112EndpointFixed.lean` | 0 | 9.484 | 6,820,892 | The repaired endpoint and target equality passed. |

The foundation consists of original lines 2–1384 inclusive and four axiom-print commands before the namespace closes. Original line 1385 begins `cutState0`. The intended audits were `OMA.W315Gap112.check_sound`, `OMA.W315Gap112.splitClosed`, `OMA.W315Gap112.forceClosed`, and `OMA.W315Gap112.conflictClosed`. The process produced no axiom list for these four declarations. Foundation source SHA-256 is `1302dae1d0a91dc3f72678fa5b41235727ed560a296896d1253c4ac7c477a62f`.

The endpoint diagnostics retain original source lines 3–42, 105–203, and 224–226 for the initial state, coloring, compatibility lemmas and closure definition. Lines 3972–4013 supply the original `Forces` and `force112`. The endpoint theorem at original line 4014 gains the ordinary parameter `(finiteObstruction : Closed initial)` and keeps its original H1 conclusion. Its proof body, original lines 4015–4074, keeps the worker's original text except for the one-line change in the repaired copy. No cut replay or catalog `OMA.solution` declaration is part of either diagnostic.

The independent `ExpectedGap112` guard spells out the entire catalog proposition. `guardMatches` proves equality with the copied H1 declaration by `rfl`. The original diagnostic source SHA-256 is `9a73531f61642dd67ba140d5d58c3953216d0ccf23f2882551f2ee36a2e61540`. The repaired diagnostic source SHA-256 is `e8293baf668c267c9daed59398f5a356dd32bac1518ca1e5c1e40be06f2e95a9`.

## Successful axiom audit

| Declaration reported by Lean | Axioms |
| --- | --- |
| `OMA.W315Gap112.force112` | `propext`, `Classical.choice`, `Quot.sound` |
| `OMA.W315Gap112.endpointCase` | `propext`, `Classical.choice`, `Quot.sound` |
| `_private._stdin.0.OMA.W315Gap112.guardMatches` | `propext` |
| `_private._stdin.0.OMA.W315Gap112.guardedEndpoint` | `propext`, `Classical.choice`, `Quot.sound` |

The successful log is `endpoint-fixed.log`. The adjacent JSON files record arguments, UTC times, exit codes and resource measurements. The failed original endpoint log contains Lean's error-recovery `sorryAx` output. Only the successful run supports the axiom table above.
