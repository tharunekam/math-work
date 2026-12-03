# Final owner endpoint and successful-run binding

**Result: PASS. The successful owner run proves the same literal all-index integrality statement reviewed before compilation. It supplies the integrality conjunct for every `n ≥ 2` and prime `q > n`; the separate nonnegativity conjunct remains outside this result.**

Reviewer: `/root/integrality_review`. Repository: `tharunekam/open-math-agents`. No owner source was edited and no remote writes were performed.

## Immutable source and actual run

The final source commit is `154cc07acfd97da6c42f3e215ccd9e7ce88f49b7`. A direct read-only GitHub API lookup confirms [run 46362039687](https://github.com/tharunekam/open-math-agents/actions/runs/46362039687) completed successfully at precisely this commit. The exact endpoint and guard files are byte-identical to the previously reviewed files at `87fcf235792f97eece913ccd8410bf84ad600317`.

| File | SHA256 | Git blob |
|---|---|---|
| AllIndexIntegrality.lean | `0ce82703fee4d1b03d2a9ba91db8667514be1d87e82220a52280ecbd0bd8758f` | `5efc739ad2582584c5ecc4b82c4d77d906e6462b` |
| AllIndexGuards.lean | `62327b8ce0c4dd08072d083d8690d81ad34a88db7d10ef3e5f24cf6fe375dcd0` | `1573519c550126d1ce8c574afcac065bbc8be658` |
| verification_manifest.json | `861098bcd0aae5490fafa42b93953b57bebb37c2cd7205c2ff280773c38b7635` | `571f007e4f7b4782fd22e1b20244de88012f1e9d` |

Primary sources: [endpoint](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexIntegrality.lean), [literal guards](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/AllIndexGuards.lean), and [manifest](https://github.com/tharunekam/open-math-agents/blob/154cc07acfd97da6c42f3e215ccd9e7ce88f49b7/research/math-fleet/workers/w07/verification/verification_manifest.json).

## Exact mathematical scope

Set

\[
M=n\prod_{p\le n,\ p\text{ prime}}p.
\]

The final root-qualified literal guard has only the hypotheses `n q : ℕ`, `2 ≤ n`, `q.Prime`, and `n < q`, and proves

\[
\exists z\in\mathbb Z:\qquad
M\sum_{d\mid M}\frac{[X^n]\Phi_d(X)+[X^n]\Phi_{dq}(X)}{2d}=z
\quad\text{in }\mathbb Q.
\]

The polynomial coefficients in this literal guard are over `ℚ`. The definition of `scaledCyclotomic` expands to exactly this expression; no rounding, integer coercion in the wrong direction, omitted factor of two, or substituted finite model appears in the final conclusion. The exact `CyclotomicBridge.lean` source was also read at the final commit and matches its manifest hash `df01d0110329b82044d4202b6949ae3d02e185f9acda1c658559a80c27ec44a0`.

There is no extra even-index condition, no supplied coefficient-expansion premise, no assumed pairing identity, no square-free hypothesis on `M`, and no condition such as `4 ∣ M`. The prime nondivisibility needed for individual divisors is derived from `q > n` and `d ∣ M`.

For `n ≥ 5`, the source derives the actual cyclotomic-to-finite-Euler identity for each relevant divisor and discharges the finite expansion premise of the partition parity theorem. The exceptional small indices are handled by the exact existing `n=2` and `n=3` results and the even-index result at `n=4`. The normalized polynomial `1-X` at index one agrees with ordinary `Φ₁=X-1` in degrees at least two, matching the final index hypothesis.

## Receipt cross-check

I independently compared the final manifest to the downloaded `w07_evidence/verification.json` (SHA256 `c64cedfd8c5f09836d7d9c8b2a6df66efce77f6b3b7190b47b3d9c85b0654e57`). Its manifest digest equals the final connector-read manifest digest. All 28 source-file hashes match, all 198 listed target names match the audited declaration names, and all 29 checks report exit code zero. Those checks comprise the 28 source modules, including the root-qualified guard module, plus the complete axiom audit.

Every recorded axiom is in `{Classical.choice, Quot.sound, propext}`. In particular, `OMA.Research.A086811.scaledCyclotomic_is_int` reports exactly these three allowed axioms, with no `sorryAx`. The receipt records Lean `4.33.1` at `819816b2e0a3bf405af45ae5c7af2491d8f5bee6` and Mathlib `0df444a360eaa60ab8c11dca51a86af692955474`, matching the final manifest. The complete artifact provenance and runner chain are separately reviewed by `/root/github_triage`; this review binds the literal endpoint and source to the successful receipt, and does not claim that I launched a second Lean run.

## Adoption decision and limits

The owner endpoint now provides the complete literal integrality conjunct. The complementary branch does not need a duplicate sixth batch for the small-index and primorial specialization. Its fifth batch proving an arbitrary-`M` interface is a separate, stronger interface and can continue through its already-reviewed surgical retry.

This endpoint does not prove general nonnegativity or the full catalogue conjunction, and the official catalogue checker was not run. It is a formalized result of known ordinary mathematics, with no novelty claim. Older comments in the frozen source still describe its then-pending compilation; the actual successful receipt is the status evidence for this review.
