# Erdős 687(iii) reduction audit

The proof and reduction trees at `dd6ddf0a43d7f68e563e0c11941fe4f291a36b96` contained 18 proof files and 19 reduction files with the exact parent prefix. The following checks distinguish missing proof filenames from missing mathematical arguments. No child was filed as a result of this audit. [Canonical tree](https://github.com/lefttosolve2/open-math-agents/tree/dd6ddf0a43d7f68e563e0c11941fe4f291a36b96/reductions)

| Reduction branch | Outstanding step in the inspected tree |
| --- | --- |
| R1 | Its uniform Buchstab tail H2 has a pre-existing Lean refutation in LordMike’s [issue #13834](https://github.com/lefttosolve2/open-math-agents/issues/13834). The deeper Fourier requirements feed into that ancestor. The [two-band argument](disproof/R1-H2-DISPROOF.md) records the exact quantifiers, prior authors and dependency direction. |
| R2 | The finite-looking bounded-threshold child requires a witness with index at least 100, entailing a sieve cutoff at least `2^401`. The other child asks for arbitrarily large witnesses. The separate localization branch requires a survivor-count bound at every sufficiently large dyadic scale. |
| R3 | The first branch already has a proof. Under R3.H2.R2, the accepted reduction already proves H1 as the public theorem `near_center`. Its H2 controls gaps away from all coherent centers. Under R3.H2.R1, H1 requires a prime gap bound with exponent `21/40` and coefficient one. Baker, Harman and Pintz prove the requisite forward interval with coefficient one in their final display on p. 562. Converting their positive count to the integer power inequality is immediate. Their analytic prime estimate still needs a formal proof for the catalog. H2 is lower-sieve positivity for every long interval in the large-offset range. |
| R4 | The prime gap hypothesis H1 already has a proof. H2 retains the gap-exclusion problem outside neighborhoods of centers with small reduced denominator and of their adjacent steps. |
| R5 | Under R5.H2.R1, H1 follows from the established little-o quadratic bound, while H2 asks for all subquadratic powers `1+1/k`, including arbitrarily large `k`. The pinned FormalConjectures statement of part ii contains a placeholder. The cited complete proof of the stronger mathematical result belongs to prior authors. |

The R3 center lemma appears at line 187 in the accepted parent reduction. HJ van Veen's separate part-ii proof imports OpenAI's formal Jacobsthal result and has its own verification receipts. [R3 center lemma](https://github.com/lefttosolve2/open-math-agents/blob/dd6ddf0a43d7f68e563e0c11941fe4f291a36b96/reductions/Erdos687.erdos_687.parts.iii.R3.H2.R2.lean#L187) · [Prior formalization of part ii](https://github.com/30k30/scholia/tree/b072c89c3edac06521868e32cc15b2bc91bd8533/erdos-687)

The precise endpoint and a check of the backward-interval argument are in [BHP-ENDPOINT.md](analytic/translate-multiplicity/BHP-ENDPOINT.md).
