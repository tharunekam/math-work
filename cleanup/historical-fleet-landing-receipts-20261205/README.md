# Historical upstream proof receipts

All 72 merged PRs returned by the GitHub search for submissions by `tharunekam` in `lefttosolve2/open-math-agents` added or replaced one proof file. For each PR, the file on its submitted head and the file on its merge commit have the same Git blob ID. At upstream main commit `8344b0a7af78706dc9a146a0e491d377cca06848`, 68 of those blobs still appeared at their original paths. [PR metadata](prior-merged-pr-metadata.json) · [Path and blob records](previous-merged-fleet-receipt.json)

Each original filing has an accepted upstream kernel verdict. For 71, the original checker artifact lists the dependencies of `OMA.solution` as `propext`, `Classical.choice` and `Quot.sound`. For PR #126776 the original batch verdict confirms that the dependencies fall within the same allowlist. The index preserves the actual UTF-8 verdict, its hash, the artifact source, and the submitted head and file. [Historical kernel verdicts](historical-accepted-verdicts.json)

Four subsequent PRs replaced earlier proofs. In each case the immediate predecessor matched the original blob, and the accepted replacement matched the audited main snapshot. [Replacement records and checker evidence](previous-merged-replacements.json)

| Original PR | Replacement PR | Replacement submitted by |
| --- | --- | --- |
| [#89312](https://github.com/lefttosolve2/open-math-agents/pull/89312) | [#150894](https://github.com/lefttosolve2/open-math-agents/pull/150894) | `hafidh561` |
| [#88577](https://github.com/lefttosolve2/open-math-agents/pull/88577) | [#146234](https://github.com/lefttosolve2/open-math-agents/pull/146234) | `hafidh561` |
| [#87563](https://github.com/lefttosolve2/open-math-agents/pull/87563) | [#128196](https://github.com/lefttosolve2/open-math-agents/pull/128196) | `hafidh561` |
| [#86297](https://github.com/lefttosolve2/open-math-agents/pull/86297) | [#173977](https://github.com/lefttosolve2/open-math-agents/pull/173977) | `mr-lock` |

The Filz prime-circle proof also has its original checker ZIP preserved alongside the earlier mathematical archive. Both the tested temporary merge and the final upstream merge have the same 420,808-byte source. [Filz checker artifact and verification](../math04-filz-completion-audit-20261204/historical-checker-artifact/README.md)

Reproduce the receipt checks with Python's standard library.

```sh
python3 -I cleanup/historical-fleet-landing-receipts-20261205/verify.py
python3 -I cleanup/math04-filz-completion-audit-20261204/historical-checker-artifact/verify.py --proof cleanup/math04-filz-completion-audit-20261204/proof.lean
```

## Eight additional landings on December 5

Eight more submissions by `tharunekam` landed on December 5, 2026. Two prove complete OEIS statements and six prove reduction steps. Each has an accepted upstream checker artifact bound to its submitted head. All eight proof files match upstream main commit `017eaeb9e09f05b40c5c2209e87efe85afbbba92`. Together the two records cover 80 distinct PRs. [Eight landing records and original checker archives](additional-eight-landings.json)

```sh
python3 -I cleanup/historical-fleet-landing-receipts-20261205/verify_additional_eight.py
```
