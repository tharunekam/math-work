# MO393297: checked alternative proof; prior solution discovered

**Publication status: withdrawn as a duplicate whole-problem solution.** The final PR-timeline audit found an earlier complete counterexample in [AndrewG179’s batchPR173392](https://github.com/lefttosolve2/open-math-agents/pull/173392). See [prior-work correction](PRIOR_WORK_CORRECTION.json) and the [independent overlap review](earlier-batch-audit/review/REVIEW.md). The statement has not landed, but a prior unmerged solution still counts as prior work. Our independently written implementation remains valid and available as supporting evidence. No new solution, proof PR, merge or prize is claimed.

The entire proposed counterexample statement has been proved in Lean 4.33.1.
The unmodified project checker returned **accepted**, and an independent review
verified the exact input bytes, the canonical checker, the statement type and
the permitted axioms. This local result uses the exact pending statement from
[@marcusbuffett's PR159007](https://github.com/lefttosolve2/open-math-agents/pull/159007).
That statement was still open and unmerged at the last readback. Our proof has
not been filed or merged upstream.

## Complete proof and evidence

- [Proof submission](proofs/mo-393297.lean): `OMA.solution`, SHA-256
  `863da72b6e9a0a89ff109fdf9ccdaa08e41639f996583997b3680a7b968ed544`.
- [Ordinary mathematical argument](research/PROOF.md).
- [Exact type and axiom receipt](KERNEL_RECEIPT.json), with the independent
  [expanded type guard](integration/ExactGuard.lean).
- [Official checker receipt](OFFICIAL_CHECKER_RECEIPT.json) and
  [raw accepted verdict](official-run/check-IF8lh10F/verdict.json).
- [Independent final checker review](reviews/official-review.json).
- [Proof-only patch](publication/proof-only.patch),
  [PR body](publication/PROOF_PR_BODY.md), and
  [publication prerequisites](publication/PUBLICATION_CHECKLIST.json).

## Mathematical result

Let `f = Real.smoothTransition`, a smooth function which is zero on
`(-infinity,0]`, one on `[1,infinity)`, and takes values between zero and one.
Set `v(t,x) = f(t)` and `y(t,x) = 2*f(t-x)`. These functions are globally smooth.
They solve `y_t+y_x=0`, satisfy `y(t,0)=2*v(t,1)`, and have zero initial output
throughout `[0,1]`.

The spatial L2 norms are bounded by 1 and 2. Both attain those bounds throughout
the positive-measure time interval `(2,3)`. Their time essential suprema on
`(0,4)` are therefore exactly 1 and 2. The proof establishes the finite values
in the extended nonnegative reals before converting them to real numbers.

The boundary input norm is at most 2, since its square is at most 1 on `[0,4]`.
The boundary output norm is at least 2, since its square equals 4 on `[2,3]`
and is nonnegative elsewhere. For every positive M, half the weighted input
is at most `1/2 + M`, while the weighted output is at least `2 + 2*M`.
The strict gap is at least `3/2 + M`. The same pair of smooth functions works
for every positive M.

This answers the displayed fixed-horizon assertion in
[MathOverflow393297](https://mathoverflow.net/questions/393297/contraction-like-inequality-how-to-deal-with-the-boundary-term)
with scalar transport speed 1, zero lower-order and forcing coefficients,
boundary multiplier 2, spatial length 1 and time horizon 4. It does not rule
out a corrected theorem with a sufficiently small selectable time horizon.
No cash prize has been verified for this problem.

## Attribution and publication

The proposed statement and the scalar counterexample direction are due to
@marcusbuffett. The w03 research lane supplies explicit smooth witnesses, the
complete formal proof, and the verification packet. The proposed statement is
included here as an immutable research dependency with its original credit.

The prior publication plan below is superseded by the duplicate-work correction. It must not be acted on automatically. A separate, explicitly coordinated maintenance contribution would need to be agreed first.

The former plan was proof-only publication after the original author's statement was admitted.
The publisher must read the admitted statement from current canonical `main`,
check its exact type and bytes, recheck this proof, and respect any earlier
filing. Then it can create a clean branch from `lefttosolve2/open-math-agents:main`,
push the single proof file to `tharunekam/open-math-agents`, and file the
`[batch]` PR. Canonical landing must be observed before recording completion.

The resumed browser connection was unavailable, and the connected GitHub
integration rejected the attempted upstream discussion comment with HTTP403.
The comment was not posted. Its exact draft and the publication evidence are
preserved for the authorized publisher. These access results do not change
the complete proof or its accepted local checker result.
