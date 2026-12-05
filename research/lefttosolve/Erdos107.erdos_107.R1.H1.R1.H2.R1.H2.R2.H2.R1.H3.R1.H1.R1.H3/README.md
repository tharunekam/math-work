# A finite orientation case of the Erdős–Szekeres reduction

Lean proves `OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1.H3`, the H3 case of the split registered by Paulo Geyer. The statement concerns signs on triples of 16 ordered points and fixes seven of those signs. [Registered reduction](https://github.com/lefttosolve2/open-math-agents/pull/168678)

## Proof

The packet rule restricts the signs on the four triples of any ordered quadruple. A chain of consecutive equally signed triples then determines the signs on every triple of the chain. We encode the packet rule, the seven prescribed signs, and the negations of four possible outcomes as clauses. The clause rules and their semantic proofs come from the earlier W40 work on a different case. [Geometric clauses](https://github.com/tharunekam/math-work/blob/d8c303388b719337281c98e2fa5e75abfe02b9dc/research/math-fleet/workers/w93/geometric_cnf.py)

A refutation shows that the coloring has a positive chain of length five, a negative chain of length six, or two oppositely signed chains with common endpoints and lengths four and four or three and five. H3's assumptions exclude the first two outcomes. In each remaining case the chains give the two finite sets in the conclusion. [Independent Lean replay](https://github.com/tharunekam/math-work/actions/runs/47488622142) · [Exact finite-set argument](https://github.com/tharunekam/math-work/actions/runs/47490176504)

## Verification

The modular proof compiles against the seven registered reduction ancestors on Lean 4.33.1. Its final declaration is `OMA.solution`. The kernel reports `propext`, `Classical.choice`, and `Quot.sound`. The recorded source digest covers the exact module used for this check. [Kernel verification](https://github.com/tharunekam/math-work/actions/runs/47490176484) · [Verification record](verification/modular.json)

The upstream single-file checker also accepted the 517,826-byte submission. Its SHA-256 is `a54f8f786691aebd4417c28b8680467b42e1a58cc816d94bf9c7769b0926530a`. An independent review reconstructed each geometric input and replayed the entire embedded certificate to the empty clause. [Accepted proof](../../../verification/oma-publication/proofs/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H3.lean) · [Raw verdict](../../../verification/oma-publication/receipts/Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H3.R1.H1.R1.H3.json) · [Independent review](verification/independent-review.json)
