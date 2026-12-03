# Independent source review of the complete MO393297 Lean proof

**Source verdict.** The final candidate proves the entire pending existential statement, using smooth witnesses and the three norm definitions from that statement. The proof body is independent of the statement's admitted placeholder.

| Object | SHA-256 |
| --- | --- |
| Final `proofs/mo-393297.lean` | `863da72b6e9a0a89ff109fdf9ccdaa08e41639f996583997b3680a7b968ed544` |
| Pinned `OMAStatements/S_mo_393297.lean` | `0472095844ef0c1c448d1cf313bd755dcacd9353795db3971abde153f557b2e3` |
| Archived version with written-out theorem type | `2a80a52a1ce83e50ac2c7a2bd3c150e781569d1674f8ca1ba2b367e5a6929284` |
| Independent `integration/ExactGuard.lean` | `6c76f3aae362fc59e32bebe851819c82cf253bfe49c1c131ac88749f23b10719` |

I inspected the entire candidate, its dependency statement and both guards. The only change between the archived and final candidates is the annotation of `OMA.solution`. The final annotation uses the project-required `type_of% @OMA.S_mo_393297.main`. This retrieves the statement's type. The proof body constructs the existential witnesses directly and does not invoke `main`. The archived annotation matches the original statement's full proposition after whitespace normalization. The expanded independent guard fixes each time and boundary norm to its root-qualified definition and gives that same proposition. The second guard checks `OMA.solution` directly against `type_of% @_root_.OMA.S_mo_393297.main`.

The local helpers construct `output` and `input` in the required order. They prove global joint smoothness, classical partial derivatives summing to zero, the exact boundary relation, and zero initial data including the endpoints. The interval-integral bounds use continuous, integrable traces and the genuine integral over each specified interval. The essential supremum lower bound uses the nonzero restriction of Lebesgue volume to $(2,3)$, then monotonicity under absolute continuity with respect to volume restricted to $(0,4)$. The upper bound is global. The proof establishes equality in `ENNReal` with `ofReal 1` and `ofReal 2` before converting either value with `toReal`. The final two multiplication inequalities use $M\ge0$ in the requisite directions, leaving a positive margin of at least $3/2+M$ for all $M>0$.

The only occurrence of the imported `main` in the final candidate's executable source is the type annotation. The helpers use the genuine imported definitions and standard Mathlib theorems and tactics. I found no placeholder proof, axiom declaration, native-evaluation proof, environment-modifying tactic or redefinition of a statement norm. The original pending statement's `main` itself carries its expected `sorry`. A dependency report for `_root_.OMA.solution` tests whether that placeholder entered the completed proof.

The statement and scalar counterexample direction retain `marcusbuffett`'s attribution. The file imports the separately supplied original statement. Its mathematical scope is the fixed-horizon example in the ordinary review. Submission and upstream acceptance depend on the original statement's admission.

## Final kernel evidence

I read the complete-source and dual-guard receipts and their logs, recomputed the candidate, statement, and guard hashes, and matched each against both receipts. The complete 301-line, 11,769-byte final proof compiled successfully at 23:00:36 UTC on December 3, 2026. The log is empty. At 23:01:08 UTC the independent dual guard compiled successfully and printed exactly `'OMA.solution' depends on axioms: [propext, Classical.choice, Quot.sound]`. This transitive dependency audit excludes the original statement's `sorryAx` from the proof. The earlier warning in the separately compiled prerequisite corresponds to that statement's expected placeholder.

| Evidence | SHA-256 |
| --- | --- |
| `logs/full-proof-final.receipt.json` | `f61bc689274fc8c774170974df358473bf95eabac56cc18bcbcf214c40be59e0` |
| `logs/full-proof-final.log` | `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855` |
| `logs/exact-guard.receipt.json` | `97702c4250df6eab6967a716227e072f222009061ea144063f22e80ea23feace` |
| `logs/exact-guard.log` | `af941ee69dd7233461eab6de70b06fc5648471f014dc4ce4b1eb6f65ae9a5d5c` |

The project linter returned `ok: true`, identified the proof's target declaration, and identified `statements/mo-393297.lean` as its prerequisite. A run of the unmodified project checker against the privately staged proof and statement was in progress when this kernel review was recorded.
