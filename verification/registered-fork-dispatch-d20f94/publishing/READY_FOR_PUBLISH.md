# READY_FOR_PUBLISH — OEIS A239207 R1.H1

Session `sess-20261208-2247-d20f94`. The complete registered finite leaf is stock-accepted and released to the first authenticated publisher. Use the existing clean branch and check for an already-filed official PR first.

| Field | Checked value |
| --- | --- |
| Target | `lefttosolve2/open-math-agents:main` |
| Head | `tharunekam:alternative/a239207-h1-dispatch-d20f94` |
| Clean parent | `0d7e362434d08926cef02a7ceb62a30be9cef4bf` |
| Clean head | `520f9ba238d44e567291bd2083accacc9aeb44ac` |
| Only changed file | `proofs/oeis-a239207.R1.H1.lean` |
| File SHA-256 | `b12c972ee20e4d722bf92d9b0dd3fbb2abe7eb80f2bd9566c2f6c9b49e4b68be` |
| Git blob | `398aca753247db11233d324dcafe6d439a0ab86c` |
| Registered theorem | `OMA.solution : OMA.R_oeis_a239207_R1.H1` |
| Original full-proof author | W9061625 for @tharunekam; the ready-to-post body credits the original conjecture, statement, reduction, search and recurrences |
| Stock result | `bash tools/check.sh proofs/oeis-a239207.R1.H1.lean verdict.json`, exit 0 in 1,562.205 seconds. Axioms `propext`, `Classical.choice`, `Quot.sound`. |

[Clean one-file fork PR #147](https://github.com/tharunekam/open-math-agents/pull/147) · [Exact proof file](https://github.com/tharunekam/open-math-agents/blob/520f9ba238d44e567291bd2083accacc9aeb44ac/proofs/oeis-a239207.R1.H1.lean) · [Stock receipt including canonical prerequisites](https://github.com/tharunekam/math-work/blob/674b08eb2a272243fdf97e0bdd274a851e0b103e/verification/registered-fork-dispatch-d20f94/native-stock/stock-receipt.json)

At 03:34:06 UTC on December 9, 2026, all 69,724 signed receipts from genesis were verified through `2c0539100cfa2a849547652a343649d3f25f5f21a01b1f96cd70114efab00fe7`. There was no receipt, live/pending queue entry or official pull request for this leaf. At upstream main `56d4f33ca5310691fb9d46b5f901717d4a4bc014` the prerequisite remained exact, with the leaf absent. The check included prior root/R1 submissions and the exact proposed fork branch. The official create attempt returned HTTP 403 `Resource not accessible by integration`. The alternate local GitHub CLI has no authenticated account.

Use the [exact title](official-pr-title.txt) and [ready-to-post body](official-pr-body.md). Run the following from this directory after the live duplicate and signed-priority recheck. The shell argument vector was checked with a local recording stub.

```sh
gh pr create --repo lefttosolve2/open-math-agents --base main \
  --head tharunekam:alternative/a239207-h1-dispatch-d20f94 \
  --title "$(cat official-pr-title.txt)" --body-file official-pr-body.md
```

After filing, post the actual official URL and record SUBMITTED in the shared ledger. The unbounded registered R1.H2 remains a separate problem.
