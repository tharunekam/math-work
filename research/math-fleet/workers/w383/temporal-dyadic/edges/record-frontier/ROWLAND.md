# Earlier work on the right-coordinate records

Eric Rowland identifies the right-return sequence in the reflected, left-justified version of Rule 30. In W383 notation his a(r) is the first right-moving position that differs from the initial row after 2^r updates. Sections 1–3 give the strict increase, the dependence of arbitrary return times on their 2-adic valuation, the exact correspondence with the contiguous black edge block one time step earlier, and the singleton record values through r=40. In particular 24 and 25 at r=8 and r=9 are published numerical values. W383 supplies kernel checks of those pins; the pins and the underlying record sequence originate in this earlier work.

Rowland's Lemma 1 proves preservation of the first discrepancy for right-bijective rules. His Theorem 1 gives the dyadic returns, and §3 asks for information about the growth of the **pointwise minimum** of the record index over rightful initial rows. The question does not assert that any single initial row realizes every pointwise minimum. The W383 Newton restart gives information uniform in initial bits when the record sequence exists. WRITE-UP STATUS: the generic binding is being kernel-tested and no literature priority claim is made. The certified singleton estimate is in ALL-SCALES.md. The Coven–Pivato–Yassawi odometer and the sponsor’s Lean formalization are also prior art for the abstract orbit structure.

- Eric Rowland, “Local Nested Structure in Rule 30”, Complex Systems 16 (2006), section 3, especially pp. 8–10. https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf
- OEIS A094605, periods of the right diagonals. https://oeis.org/A094605
- Coven, Pivato and Yassawi, “Prevalence of odometers in cellular automata”. https://arxiv.org/abs/math/0511030
- Wolfram Institute, Rule30PrizeKit, equivalents/Rule30Equivalents/Odometer.lean, source blob 7d4b976641c564e79e53c3c0ef74076e572a3b20. https://github.com/WolframInstitute/Rule30PrizeKit

The full stationary frequency prize remains open.
