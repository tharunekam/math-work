# Source and Lean statement review for MathOverflow 474969

I compared Pablo Spiga’s question, the preserved community proposal, the proposed Lean statement and the type of the checked proof. The proposed statement expresses the entire inequality in the question. I found no missing parameter case or mathematical obligation between the original wording and this statement. The existing proof supplies the result under that proposed statement. [Original question, July 13, 2024](https://mathoverflow.net/questions/474969/inequality-involving-factorials)

## Domain and expression

| Original question | Proposed Lean statement | Equivalence |
| --- | --- | --- |
| Positive integer $p>1$ | `p : ℕ` and `2 ≤ p` | The allowed values are exactly the integers $2,3,\ldots$. |
| Nonnegative integers $a_0,a_1$, with $a_0\le p-1$ and $1\le p\le a_1$ | `a₀ a₁ : ℕ`, `a₀ ≤ p - 1`, `p ≤ a₁` | The natural-number type enforces both lower bounds of zero. The bound $2\le p$ implies $1\le p$ and makes $p-1$ ordinary integer subtraction. |
| Product over $b=1,\ldots,a_1$ | `Finset.Icc 1 a₁` | Both endpoints are included. On this interval $a_1-b$ agrees with natural subtraction. |
| Factor $(a_0+bp)!/(a_0!b!)$ | `((a₀ + b * p).factorial : ℝ) / ((a₀.factorial : ℝ) * (b.factorial : ℝ))` | The division is real, and both factorials in the denominator are positive, including at $a_0=0$. |
| Exponent $\binom{a_1}{b}p^{-b}(1-1/p)^{a_1-b}$ | `(a₁.choose b : ℝ) * (1 / (p : ℝ) ^ b) * (1 - 1 / (p : ℝ)) ^ (a₁ - b)` | The natural binomial coefficient is cast to a real. Both inner powers have natural exponents, and the whole expression is the real exponent of the factorial ratio. |
| Upper bound $[(a_0+a_1p)!/(a_0!a_1!)]^{1/p}$ | The same factorial ratio at `b = a₁`, raised to `1 / (p : ℝ)` | The direction is $\le$ in both versions. |

The author mentions $a_1=1$ in a comment. The question’s hypotheses require $a_1\ge p\ge2$, so the comment introduces no additional case. The prepared proposal states the same hypotheses as a question and discloses the existing proof. [Preserved proposal](https://github.com/tharunekam/math-work/blob/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/admission/mo-474969.json)

## Source and verification evidence

I independently computed the following SHA-256 values from the two source files during the review and compared them with the archived receipt.

| File | Bytes | SHA-256 |
| --- | ---: | --- |
| Proposed Lean statement | 979 | `1baf643fad4c12a6c016aa0b14e56e11940be43a61c59263a03467b180b827ac` |
| Lean proof | 8,265 | `ba9fa537ce5e3b22962dbe714b6d5c6bfe72512a4bfdea3a09b3deba9f0465e8` |

The implementation first bounds each logarithm of a factorial ratio by the chord joining the values at zero and $a_1$. Averaging with the binomial weights uses their exact first moment $a_1/p$. The final declaration is `OMA.solution : type_of% @OMA.S_mo_474969.main`. [Proposed statement](https://github.com/tharunekam/math-work/blob/b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6/research/math-fleet/workers/w03/runs/20261203T1141Z-mo474969/submission/statements/mo-474969.lean) · [Proof](https://github.com/tharunekam/math-work/blob/f8c48f00f8a2bf987d57770f508fb36366f513ee/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/proof/proofs/mo-474969.lean)

The archived standalone Lean 4.33.1 run compiled the proof and separately checked that `OMA.solution` inhabits the exact proposed type. Its reported axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`. The statement stub contains a `sorry` to declare the target type. The axiom output for the actual solution excludes `sorryAx`. I inspected the receipt without rerunning Lean. The receipt records a null official project verdict and no catalog admission. [Kernel receipt](https://github.com/tharunekam/math-work/blob/b446e9c5453a1cf3bdc9cd5bf3bf6fbc59b5cfb6/research/math-fleet/workers/w03/runs/20261203T1141Z-mo474969/integration/KERNEL_RECEIPT.json)

## Existing publication handoff

The owner’s request identifies the ordinary community-proposal PR to `lefttosolve2/open-math-agents:main` from `tharunekam/open-math-agents:math-fleet/proposal/mo-474969-924dd6484693`. It records head `2ea73a535e788be127010bbda053f92f0182dd10`, parent `37eb90517bc40d91aab4112d53f71fa90b2eed4e`, and the single added file `content/proposals/mo-474969.json` with blob `9bfd340fae10eb604d805fb451a63544a02d019d`. During this review, the direct fork file read was rate-limited. I compared the proposal text in the immutable research checkpoint. The all-state upstream search for the problem ID returned no PR at review time. [Owner’s CLI publication request](https://github.com/tharunekam/math-work/blob/41dad320886c789052b5a066c04203267bd4774e/research/math-fleet/workers/w03/runs/20261203T2157Z-foreground/commit-recovery/CLI_PUBLICATION_REQUEST.json)

The saved title is **Problem proposal: A binomially weighted product inequality for factorial ratios**. The request names `UPSTREAM_PR_BODY.md` for the exact body, with `draft=false` and `maintainer_can_modify=true`. It directs the publisher to verify the expected fork head, reconcile existing PRs for that head and base in all states, use the existing commit for a single proposal PR, and verify the resulting metadata and changed file. Following any timeout, reconcile before retrying. Community admission, separate statement admission, official proof checking and canonical merge remain downstream. This review created no remote filing and confers no project approval.
