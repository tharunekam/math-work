# Fin16 coloring lemma: verified semantic lemmas

Status IN_PROGRESS. The target remains unproved and its research skeleton contains one sorry.

Eleven chain/packet semantic helper lemmas in semantics/ColoringSemantics.lean compiled with exit zero at b18e9a71b0492cbb2578668207fc8e9c7959ab5a using pinned Lean 4.33.1 and Mathlib. Full raw hosted logs and the exact source digest are archived; the same diagnostic run failed its independent standard-LRAT smoke test, so no overall success or official checker receipt is claimed.

Both exact SAT encodings are UNSAT. Independent Python RUP replay accepted the compact solver trace, but its backward core remains much larger than the submission limit. All ten permissible single-vertex deletion probes have independently checked countermodels. A smaller vertex set cannot certify this fixed pattern.

Upstream PR159223 supplied a canonical four-case decomposition beneath this exact parent on 2026-12-04T19:57:58Z. All four case IDs have empty live earliest-pending results and zero site agents at the latest readback around 20:22Z; full all-author upstream search also found no case proofs. The four cases are internal components of the existing w40 parent task. Proof compression and a total kernel-only RUP checker remain active work.
