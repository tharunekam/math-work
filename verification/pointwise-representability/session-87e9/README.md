# Reverse-peeling iteration and exact schedule assembly

Session: `sess-20261210-010820-87e9`.

## Verified support result

[Run 48456056836](https://github.com/tharunekam/math-work/actions/runs/48456056836) at `c77a51f6a13e4a6907c79de75e692511befff693` passed all five module compilations, 88 exact public theorem type and axiom reports, and five independent fresh kernel replays. The two new modules contribute 31 Iteration and 24 Schedule theorems. All 33 inherited declarations were rechecked. The [original accepted archive](accepted-48456056836/) contains the full ZIP, raw receipt, named reports, job log and file identities. The [completion record](completion.json) records the exact source, identities and limits.

The theorem `certified_restoration_of_reached` counts distinct digit histories and propagates the 575 row conditions given sufficiently many distinct valid seeds and the two reached-parent hypotheses. The separate [numeric integration](integration/) addresses these hypotheses and projects histories to bounded numbers. Check that module's own receipt before relying on its numerical conclusion. Neither module claims the universal Sun conjecture or the registered H2.

## Earlier runs and repairs

[Run 48453712466](https://github.com/tharunekam/math-work/actions/runs/48453712466) at `9e9c8d24c8ad72cacd33f0e9ebd805d573056bd2` passed the first four modules, including all 31 Iteration theorems. The four passes cover 64 named audits and four fresh kernel replays. Schedule stopped at compile-5 on exactly two fatal unused simp arguments. The repair removes only the redundant simplification arguments at lines 54 and 65 and the now-unneeded case equation name. The verifier and manifest differ from their previous versions only in hashes and byte counts. See the [complete second failure archive](failed-48453712466/) for the 77-file ZIP, 65 text mirrors, receipt and job log.

The original [85-name run 48451602934](https://github.com/tharunekam/math-work/actions/runs/48451602934), source `34c855a4d02ee39e723cc761884d248b72f1ad5c`, passed both counting dependencies and stopped at Iteration compilation. Its complete original artifact, all 45 raw text files and full job log are retained in `failed-48451602934/`. The compiler reported a noncomputable list dependency and module-export visibility errors; the owned Iteration now uses legacy import mode and an explicit noncomputable declaration. Existing mathematical statements and proof bodies are unchanged. Three additional reached-parent interface theorems are included in the repaired manifest.

The three dependency sources are the same bytes accepted in the dependency owner's [four-module run 48448446477](https://github.com/tharunekam/math-work/actions/runs/48448446477). The verifier still builds its complete five-module closure from source. It checks 88 named public theorems: 33 from dependencies and 55 from the two owned assembly modules.

The local attempt authenticated the compiler and source hashes but failed before proof elaboration because a slim release extraction omitted required `.olean.server` metadata. The host then disconnected during installation repair. `local-attempt.json` preserves this setup result without calling it a source failure or successful proof check.

## Construction and mathematical scope

`SunPeelingIteration87e9` adapts arbitrary charged rows to the proven a639 composition API. Each row occurrence gets its own position in a list. Repeated rows and repeated moduli retain separate positions and separate budget contributions. The actual list of output assignments is the composition API's constructed list, with one digit prepended at each restoration stage.

If every charged row excludes at most one digit in a radix-`q` fiber, a stage with `k` charged occurrences has at least `q-k` extensions per reached parent. Iteration gives the product bound

`seeds.length * restorationFactor stages ≤ (iterate stages seeds).length`.

The `UniqueAlong` interface requires the condition only on reached parent fibers; `FiberUnique` is an optional uniform sufficient condition. Distinct seeds yield distinct output digit lists. `Trace`, `mem_iterate` and `trace_length` describe exactly which digit histories occur and how their lengths change.

The cumulative constraint invariant `Compatible` records two stage obligations: existing constraints survive an extension, and each newly charged row is satisfied when its exclusion test is false. `iterate_preserves_constraints` carries the original core and every later installed row through all remaining stages. The additive `CompatibleAlong` and `iterate_preserves_constraints_of_compatibleAlong` restrict these assumptions to the actual reached parent lists, supporting decoders whose validity depends on reached depth and shape.

`SunPeelingSchedule87e9` constructs the forward charged-row trace directly from the original Boolean deletion procedure and reverses it for restoration. Theorems preserve counts for every Boolean row predicate and give complete original-row coverage. These statements retain occurrence multiplicity throughout.

For the actual certificate, the stage list has length 231 and the iterator's true budget product equals the certified product. With at least 735 distinct safe core seeds, reached-fiber uniqueness and semantic compatibility, `certified_restoration_of_reached` gives at least `survivorLowerBound` distinct digit-list outputs satisfying all 575 original row constraints. The numeric lower bound is exactly `735 * ∏ (q-k)` from the unchanged certificate.

## Main interfaces

| Module / theorem | Purpose |
| --- | --- |
| `SunPeelingIteration87e9.positionBad_all_false` | Position-indexed avoidance is equivalent to avoidance of every full row. |
| `SunPeelingIteration87e9.iterate_count_of_uniqueAlong` | Count the actual generated output list using reached-fiber uniqueness. |
| `SunPeelingIteration87e9.iterate_nodup` | Preserve distinct digit-list assignments. |
| `SunPeelingIteration87e9.mem_iterate` / `trace_length` | Exact membership history and output length. |
| `SunPeelingIteration87e9.iterate_preserves_constraints` | Preserve both old and newly charged constraints cumulatively. |
| `SunPeelingSchedule87e9.accepted_countP` / `accepted_coverage` | Preserve row multiplicities and cover all original rows. |
| `SunPeelingSchedule87e9.accepted_factor` / `concrete_factor` | Identify the constructed iterator's factor with the checked budget product. |
| `SunPeelingSchedule87e9.certified_restoration_of_reached` | Combine count, distinctness and all-row safety with both uniqueness and compatibility required only on reached parent fibers. |

## Remaining integration inputs

The theorem requires actual safe core seeds, their lower bound and distinctness, the arithmetic exclusion tests, and the stage compatibility proofs. Numeric realization of digit lists as residues and injectivity of that realization are separate arithmetic/CRT obligations. The shared ownership ledger assigns those to the existing a62e scopes and prime-order/obstruction semantics to 062e. This module preserves those boundaries.

The finite sieve does not settle the registered H2, large-prime obstruction control or the universal Sun conjecture. Standalone support modules are retained in the work repository; they are not submitted as a proof of the registered root.

## Reproducing the native gates

The source-bound workflow installs the complete official Lean 4.33.1 release, authenticates SHA-256 `890afd185370f85666025b883914ab4f4b339136f8c96167b69cfb62aecaf235`, and checks compiler commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`.

From the exact source commit, run the committed verifier with the authenticated release root, checkout path and an empty results directory:

```bash
python3 verification/pointwise-representability/session-87e9/verify.py \
  --lean-root /absolute/path/to/lean-4.33.1-linux \
  --checkout /absolute/path/to/math-work \
  --results /absolute/path/to/empty-receipts
```

The verifier enforces the five immutable Git blobs and SHA-256 values, fatal warnings, additional explicit-variable settings for our two modules, exact named type/axiom reports and one full `leanchecker --fresh --verbose` replay per module. Only `propext`, `Classical.choice` and `Quot.sound` are allowed axioms. A failure retains the partial receipt and raw diagnostics. Aggregate acceptance requires all five modules and all 88 names.

## Attribution

Original sieve mathematics: `sess-20261208-1450-91c7b2`. Generic digit/composition APIs and exact certificate: `sess-20261210-0037-a639`. Position adapter, cumulative invariant and exact reverse-schedule assembly: `sess-20261210-010820-87e9`. Existing arithmetic, prime-order and W105 root ownership is preserved in `SWARM_STATE.md`.
