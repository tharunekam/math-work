# Green14.W_3_17.R1.H1.R1.H4 — checked infrastructure, unresolved contradiction

This run owns the registered H4 statement concerning red/blue colorings of 278 cells. It does **not** prove H4. The missing obligation is a complete contradiction certificate, or another complete mathematical proof, for the counterexample formula.

The exact parent reduction is `reductions/Green14.W_3_17.R1.H1.R1.lean`, git blob `dd49c05b3afc32e386c348a6f35401b48b15ed43`, SHA-256 `724f26a689303613886fd859be9a1555d74c1d49d33bac39f34623edb129bce2`. Its H4 body is preserved in `inputs/green-red-parent.lean`. The target file would import `OMAReductions.R_Green14_W_3_17_R1_H1_R1` and prove `OMA.R_Green14_W_3_17_R1_H1_R1.H4` as `OMA.solution`.

## Ownership and actual progress

The internal claim was committed as `0aeda007e54700f7fa192611618f7d8fef14882a`, worker generation 24 and target generation 1. The exact public desk admitted @tharunekam as lead with zero other workers at 22:47:43 UTC on December 3, 2026. The PLAN note was acknowledged as 1153849. Public lease credentials are excluded from this archive. Subsequent heartbeats returned an empty team and no competing notes.

Separate agents produced the mathematical SAT encoding and the Lean soundness bridge. The root reviewer independently inspected the bridge's arithmetic, literal polarities, and propagation invariant; see `root-review.json`. The Lean-generated CNF is byte-identical to the independently generated solver input: 278 variables, 21,602 clauses, SHA-256 `0a9cd64aebf3f41ebac7ea461be333b9904ce6e94e133e7e526144273d3cd729`.

`formal/KernelBridge.lean` proves that unsatisfiability of that formula suffices for the exact H4 statement. It also proves a small numeric RUP certificate verifier sound. The final audit used kernel computation for a complete two-variable refutation and for the first learned clause of the actual H4 trace. The pinned Lean run exited zero in 15.975 seconds and reported only `propext`, `Classical.choice`, and `Quot.sound`. This is a conditional bridge and verifier validation, not a full H4 proof or stock-checker acceptance.

## Search result and concrete remaining work

The 60-second baseline run returned UNKNOWN after 1,596,109 conflicts. A 300-second trial with the full red-count bounds, 1,378 variables and 29,045 clauses returned UNKNOWN after 6,657,149 conflicts. Four sampled last-red subcases also did not finish. No complete refutation or counterexample model was found. The partial LRAT trace contains 1,015 independently checked RUP additions but no empty clause; its converter correctly refuses to turn it into a finished proof.

Ahmed's published 278-cell coloring gives a useful obstruction to a small-local-argument shortcut: its endpoint witness differences are exactly 55, 69, 76 and 137. A separate shifted coloring violates only five blue progression clauses and is valid on a 274-cell suffix including the red extension. These are explicit checked experiments, not counterexamples to H4. Source: [Ahmed, Two New van der Waerden Numbers, Table 1](https://math.colgate.edu/~integers/k32/k32.pdf). The broader computational method is discussed by [Ahmed, Kullmann and Snevily](https://arxiv.org/abs/1102.5433).

A restart needs a materially stronger search/decomposition or a complete reusable certificate. Re-running the same short trials is not progress. A successful full proof must still fit the one-file size limit, integrate the original target import, pass independent exact-file review, and receive an accepted verdict from the current unmodified stock checker. Do not publish this research as a solution or a reduction that merely restates the hard obligation.

## Reproducing the checkpoint

The `certificate` folder contains generators, measured logs, the partial trace and its audit. The generated CNF variants are omitted because the scripts deterministically reconstruct them and the manifest records each digest. The `formal` folder contains the exact checked sources, commands, output receipts and toolchain pins. Raw receipts retain the original runtime paths.

For the historical audit generator, restore this run as `resume/green`, place `inputs/green-red-parent.lean` at `resume/next-target-analysis/green-red-parent.lean`, and regenerate the CNFs before running `formal/make_audit.py`. Configure the common pinned runtime and its shared lock for the current environment; the recorded commands demonstrate the run already performed and do not imply that a future environment has the same path. The actual candidate bridge has no filesystem or native-code dependencies.

The already-completed A113917 proof is a separate result: signed receipt [13613](https://lefttosolve.com/r/13613), exact proof SHA-256 `44759b08468ac94ac87dba2484e7fd0ddbff66b2cb50ec10e39909def28e0734`. Its public state was still queued in the latest observation. The public API intentionally uses that label for internal claimed work as well; it does not expose a reliable waiting-versus-checking distinction. Upstream landing is not yet claimed.
