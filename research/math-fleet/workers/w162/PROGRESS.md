# OEIS A323748, reduction 1, hypothesis 2

The target registered by @7fff-zip is the Størmer–Ljunggren classification
of natural solutions of x² + 1 = 2 yᵐ with m ≥ 3. The possible x are 1 and 239.
J. H. E. Cohn, “Perfect Pell powers,” Lemma 1, states the classification.
The upstream report is https://github.com/lefttosolve2/open-math-agents/pull/179876.

* Reduce the exponent to 4 or an odd prime. A divisor d of m allows replacement
  of y by y^(m/d). Exponents.lean contains this conditional assembly.
* For d=4, Quartic.lean reuses the prior checked proof in upstream PR #3031 by
  @MrSeizy, retaining the original attributions to Pantelis Papageorgiou,
  Sky (ChironTheCentaur), and Luo–Lin.
* For odd prime d, factor in the Gaussian integers, absorb the unit, and
  normalize the signed linear relation. Compare the lowest powers of 2 in
  the binomial expansion separately when the prime is 1 or 3 modulo 4.
  This last branch is under development. The complete target still awaits
  a proof and an exact-checker receipt.
