# Two kernel-checked pieces of the matching and endpoint arguments

[Pinned CI run 47326727671, job 145019664290](https://github.com/tharunekam/math-work/actions/runs/47326727671/job/145019664290)
compiled both source files and separately audited the three named theorems.
It used Lean 4.33.1 at code commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`
and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`. The
[raw receipt](triangle-and-binomial-lean-receipt.json) is 1,410 bytes,
SHA-256 `91a225b9f0b9b89a32d63f06649be58bad60da64661a0ab7dc5e320c6c3de631`.
Its source hashes match the exact files. All three audits named only
`propext`, `Classical.choice` and `Quot.sound`. See also the
[compile and audit lines](triangle-and-binomial-lean-log.txt).

**Uniqueness of the division-free triangle.** In
[TriangleEvaluator.lean](../lean/TriangleEvaluator.lean),
`WastlundTriangleEvaluator.agrees` proves that every table satisfying the
original diagonal and off-diagonal equations and the base value one agrees
with an explicitly recursive evaluator at every legal index. This covers
the full original complex disk on every feasible board. The pivot
nonvanishing lemma follows the parent reduction author's credited argument.
The new uniqueness result is conditional only on satisfying the recurrence;
in particular it does not identify the physical integral by itself.

**Finite positivity through fractional pole collisions.** In
[SaturatedBinomialPrefix.lean](../lean/SaturatedBinomialPrefix.lean),
`WastlundSaturatedBinomialPrefix.positive` proves for **every** integer \(n\)
that \(S_n=\sum_{j=0}^n w_j>0\) whenever \(w_0=1\),
\(w_{j+1}=c(j-b)w_j/(j+1)\), \(b\ge0\), \(0<c<1\), and \(bc\le1-c\).
In the fractional-surplus range of the [cleared endpoint formula](CLEARED_ENDPOINT.md),
the actual constants satisfy \(bc=(1-a)(1-c)\); these hypotheses apply.

The finite proof divides at \(b=1\). For \(b\le1\), induction gives
\(w_{n+1}\ge-(1-c)c^n\), hence \(S_n\ge c^n>0\). For \(b\ge1\),
one has \(c\le1/2\), \(w_2\ge0\) and \(2|w_{n+1}|\le |w_n|\) for \(n\ge1\).
Induction now gives \(S_n\ge1-bc+|w_n|\) for \(n\ge2\).
Thus no infinite binomial expansion or limit argument is needed even for
nonintegral \(b\). The remaining endpoint identity and its application
to the original numerator are established in the accompanying mathematical
proof, not claimed as additional Lean declarations.
