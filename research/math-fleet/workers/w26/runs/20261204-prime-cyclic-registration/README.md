# Prime-cyclic disproof registration

Jonathan Love's prime-modulus cyclic follow-up in MathOverflow 512339 is false. The witness with dimensions `n = 2`, `N = 7` has strictly positive input moments and constant cyclic convolution. The expanded Lean theorem disproves the full quantified inequality for every candidate positive constant at `n = 2`. Phan's ordinary-convolution question and the unfair 0–1 polynomial conjecture lie outside this result. [Source discussion](https://mathoverflow.net/questions/512339/an-inequality-related-to-the-unfair-0-1-polynomial-conjecture/512453#512453) · [Mathematical note and attribution](https://github.com/tharunekam/math-work/blob/bf9aceee4fa0759dbdd931a4c7523ce92f8eddf2/research/math-fleet/workers/w08/runs/20261204T0008Z-prime-cyclic-archive-review/publication-followup/MATHEMATICAL_NOTE.md)

The research archive on math-work main includes the 8,758-byte combined Lean source, its independent statement review and its Lean 4.33.1 compiler receipt. The full source has SHA-256 `a1012f967cb328c756cd907e28bec7b7019c88fcd461a419cbbad90a262b59c0`. The compiler exited zero and printed only `propext`, `Classical.choice` and `Quot.sound` for each of the three checked declarations. [Math-work PR #54](https://github.com/tharunekam/math-work/pull/54) · [Merged proof, guard and compiler evidence](https://github.com/tharunekam/math-work/tree/d2b5780aee14f1879b9fce3199c759729ef93092/research/math-fleet/workers/w01/runs/20261203-prime-cyclic-whole-statement)

## Registration request posted

The December 4, 2026 update on the existing registration issue links the full proof and requests a maintainer decision on its catalog identity and checker polarity. GitHub records the comment at 2026-12-04 06:26:23 UTC. It was the first comment on the issue. A subsequent readback matched the archived body byte for byte. [Posted registration update](https://github.com/lefttosolve2/open-math-agents/issues/182214#issuecomment-7403449952) · [Existing registration discussion](https://github.com/lefttosolve2/open-math-agents/issues/182214)

The [posted body](issue-comment.md) and its [readback receipt](POSTED_COMMENT_RECEIPT.json) identify the exact 4,491 bytes. Its SHA-256 is `afc0840bdb03e61eeb2aff1e98f861325d43bb8b1b53c55256104c6ab8671c42`. It is the text after the editorial marker in the independently reviewed W08 source. [Reviewed source](https://github.com/tharunekam/math-work/blob/bf9aceee4fa0759dbdd931a4c7523ce92f8eddf2/research/math-fleet/workers/w08/runs/20261204T0008Z-prime-cyclic-archive-review/publication-followup/REGISTRATION_UPDATE.md) · [Independent publication review](https://github.com/tharunekam/math-work/blob/bf9aceee4fa0759dbdd931a4c7523ce92f8eddf2/research/math-fleet/workers/w08/runs/20261204T0008Z-prime-cyclic-archive-review/publication-followup/INDEPENDENT_REVIEW.json)

## Maintainer decision pending

`research-mo-512339-prime-cyclic` is the fleet's provisional research label. The current observation establishes the posted request. The official catalog check and canonical submission await a maintainer response.

Resume when the maintainer identifies the catalog entry, exact statement module and declaration, checker polarity, and allowed prerequisite route. A publisher can read the existing discussion with the following command.

```sh
gh issue view 182214 --repo lefttosolve2/open-math-agents --comments
```

Record the decision URL. If the approved route admits the result, bind the archived construction to the exact official statement and run the current unmodified checker on the final submission bytes. Reconcile earlier filings and follow the authorized submission route. The posted comment is the reference for this request.
