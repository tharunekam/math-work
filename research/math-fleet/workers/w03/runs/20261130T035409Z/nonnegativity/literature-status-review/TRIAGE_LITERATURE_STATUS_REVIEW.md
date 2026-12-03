# Literature consistency review: cyclotomic coefficient averages

> **Correction — historical lower-bound status is not resolved by this note.** An open conjunction $0\le e_k\le1/2$ does not establish that its lower-bound component was separately open. The survey’s extracted boundary error at $e_1$ also does not rule out a valid theorem for $k\ge2$. General nonnegativity has not been proved by this work; its separate historical status remains undetermined by the primary text retrieved here. Read [the qualification and original-source follow-up](TRIAGE_LITERATURE_STATUS_QUALIFICATION.md). This revision corrects the earlier inference; the original version remains in [published Git history](https://github.com/tharunekam/open-math-agents/commit/a667ae3e).

**Finding.** The supplied primary papers state the combined lower-and-upper bound as a conjecture and disprove a different inequality between neighboring averages. That combined statement does not determine the separate historical status of the lower bound. The survey’s extracted strict-positivity clause cannot serve as a proof of the sign claim. This is a bounded source comparison, not an exhaustive review of later literature.

## What the primary papers actually say

Write the mean coefficient as $M(a_n(k))=6e_k/\pi^2$. [Gallot–Moree–Hommersom (2011)](https://pcwww.liv.ac.uk/~karpenk/JournalUDT/vol06/no2/13GaMoHo11-2.pdf), §3, printed p. 184, gives $e_1=0$ in Table 2 and states Conjecture 1 as

$$0\le e_k\le \tfrac12\qquad(k\ge1).$$

The same paper explicitly retains this question in §10, printed p. 204, problem P5. Its subsequent remark credits Gong with the integrality of $e_k k\prod_{p\le k}(p+1)$, a separate result. These passages distinguish established integrality from the unresolved sign assertion in that paper.

[Moree–Hommersom (2003), arXiv:math/0307352](https://arxiv.org/pdf/math/0307352), §8.2, printed p. 29, Conjecture 2, separates two assertions. The second is

$$(-1)^k(e_k-e_{k+1})>0.$$

The displayed counterexample is

$$(-1)^{34}(e_{34}-e_{35})=-\frac{18059}{4626720}<0.$$

This is the disproof described in the abstract; it does not exhibit a negative $e_k$. The 2003 paper still asks about $0\le e_k\le1/2$ in §10, printed p. 42, question 2. The 2011 paper likewise distinguishes the two assertions.

## The survey discrepancy and its evidentiary limit

The [Sanna author-hosted survey PDF](https://iris.polito.it/retrieve/handle/11583/2962581/579700), §9, printed p. 14 (seventeenth physical PDF page), has extracted text giving the mean formula for $j\ge1$ and stating $e_j>0$. Read literally, that strict inequality contradicts the primary table’s $e_1=0$.

This review confirmed the extracted text, **not the printed glyph**. The screenshot interface returned only a textual image placeholder, and the attempted direct read of the same public PDF returned HTTP 403. A printed typo versus a text-extraction error therefore remains unresolved. Merely changing the boundary or inequality in our paraphrase would not provide a proof of the general sign claim.

## Consequence for the repository’s claims

Keep the session’s general nonnegativity obligation unresolved. Report the verified integrality endpoint separately, with its known mathematical provenance. When discussing the Möller disproof, specify the alternating-neighbor formula above; do not describe it as a disproof of nonnegativity. Do not cite the survey’s extracted positivity clause as closing the sign obligation.

## Scope

This review consulted the supplied 2003 and 2011 primary papers and the survey passage. It did not inspect Möller’s original 1970 paper or Gong’s original proof, and it makes no exhaustive current-literature or novelty assertion. The direct OEIS A086811/internal read returned HTTP 403, so this note adds no independent current OEIS verification. No proof source, workflow, remote state, or other repository was changed; no source PDF is included in this packet.
