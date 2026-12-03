# Independent review of the Lean minimum-cost prerequisites

Reviewer: root, separately from the implementation agent. Review completed December 3, 2026 UTC.

Reviewed source: `wastlund-zero-free/lean/CostBounds.lean`, SHA-256
`30c317a410238980ca92ec2f2bad369750414694fd4da2952e3cea380a0960f1`.
The source imports the unchanged registered statement, SHA-256
`57d864ceb55054f81c846e7d957925b4c8e19219d004b0e13e995eeef2cb9c63`.

The finite set of row/column injection pairs is nonempty exactly under the stated
`k ≤ m` and `k ≤ n` hypotheses. The set-infimum definition agrees with the finite
indexed infimum; this gives continuity of the minimum of finitely many continuous
linear functions and the lower bound for nonnegative entries. For the upper bound,
fix one injection pair and translate both images through the cyclic groups `Fin m`
and `Fin n`. Translation preserves injectivity. Summing the costs of all `m*n`
translated matchings counts each entry exactly `k` times, so their minimum is at
most `k/(m*n)` times the sum of all entries. This argument permits signed entries.
The proof handles `k=0` before introducing nonzero dimension instances, so zero
dimensions do not create an omitted case. No assertion depends on an empty
infimum convention outside the stated hypotheses.

The actual second compiler run exited zero. The complete log reports exactly
`propext`, `Classical.choice`, and `Quot.sound` for each of the six public lemmas.
The unfinished `main` in the imported source produces a warning when that source
is compiled, but its `sorryAx` occurs in none of these dependency sets. The helper
does not invoke, redefine, shadow, or assert the target theorem.

Verdict: pass for these six prerequisite lemmas and their relationship to the
original cost definition. This is not an official-checker acceptance or a proof
of the full zero-free conjecture. No upstream PR or merge is established here.
