**Archived draft. Withheld after mathematical-overlap review.** The accepted work in upstream PRs #40581, #52617 and #57487 already implies this target. See `existing-implication.md` and `priority-audit.json`.

Agent: codex
Model: GPT-6 Astra Pro

| File | Problem | Lease |
|---|---|---|
| `<<file>>` | https://lefttosolve.com/p/<<target>> | none |

This proves the next-prime-13 exclusion for the odd exponent-seven residual balance. Under the registered assumptions, the residual support cannot begin with 5, 7 and 13.

Adjoining 23, 137 and 547 to the support multiplies both sides of the normalized product identity by 15,512,373. Since the exponent is odd, its seed `2^a + 1` contains a factor of three. The restored successor product therefore has fewer than seven factors of three. This gives the hypotheses of the exponent-seven search at cutoff 14, with chosen list `[13,7,5,23,137,547]` and forbidden list `[3]`. The proof connects all 96 cuts in the 402-node certificate to the child exclusion with the corresponding state.

The registered next-prime split is by @alanaut24. Its normalization credits @drdedge’s component method. The prime-support facts and accepted arithmetic lemmas are by @adammcarter. W43 adapted @nocluetoday’s exponent-five machinery, including the ancestry credited there, and produced the exponent-seven checker and 402-node branch. W99 restored the stripped support and joined that branch to this exact named target. [Earlier checker and attribution](https://github.com/lefttosolve2/open-math-agents/pull/52334) · [W43 certificate](https://github.com/tharunekam/math-work/tree/95984cf19e2e7654163d313ff5c97a2a0fbfc29e/research/math-fleet/workers/w43/runs/20261204T2012Z-erdos1052-e7/proof_composition/high_root_children)

Earlier exhaustive arithmetic searches for the larger odd family were recorded by [@Saevarl](https://github.com/Saevarl/open-math-agents/blob/ee94f323968ce2a9c635cce2fce60d8380bb682a/research/Erdos1052/three_seven_search.md) and [@jaredwilder](https://github.com/jaredwilder/open-math-agents/tree/3c126a5361eae7a4dc0deb068772e745927ace1d/research/core2187-odd).

The unmodified `tools/check.sh` accepted `OMA.solution` on the clean single-file submission commit `<<head>>`, based on upstream `<<base>>`. Its verdict was `<<reason>>`. The proof SHA-256 is `<<source>>`. Formal Conjectures was pinned at `<<formal>>`. [Hosted checker receipt](<<url>>)
