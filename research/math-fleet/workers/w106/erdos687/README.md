# Erdős 687(iii), worker W106

**Research checkpoint.** The catalog asks whether for every ε>0 there is a constant C(ε) such that \(Y(x)\le C(\varepsilon)x^{1+\varepsilon}\) for all sufficiently large x. Here Y(x) is the longest initial interval covered by choosing one residue class per prime up to x. The uniform upper bound is open. This branch resumes the earlier W66 work on the same target. No upstream submission has been made for this checkpoint.

## Kernel-verified results

The [pinned Lean run](https://github.com/tharunekam/math-work/actions/runs/47488113386) compiled nine sources at `e8a323e24484c5e713341e1375bd9c5b919567d7`. All 27 printed axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`, or a subset of them. The workflow contains the exact commands. Its artifact includes the source hashes, compiler version, package versions, per-file output and exit codes. The [combined receipt](verification/combined-receipt.json) records the compiler output and artifact digest. The [independent review](verification/independent-review.json) covers the exact value and the general search.

| Source | Result |
| --- | --- |
| [Exact29.lean](exact29/Exact29.lean) | `Fleet687.Exact29.Y_twenty_nine` proves `Erdos687.Y 29 = 45` for the exact catalog definition. Ten explicit classes cover 45 consecutive sites. All 30 possible profiles at 2, 3, and 5 have a certificate excluding a cover of 46. |
| [DeferredCover.lean](DeferredCover.lean) | For any finite set of natural-number sites and distinct moduli, the recursive search reports success exactly when a choice of classes can leave at most the specified number of sites uncovered. |
| [GapGcd.lean](analytic/GapGcd.lean), [IntervalCapacity.lean](analytic/IntervalCapacity.lean), [RowSpan.lean](analytic/RowSpan.lean) | Exact tests for the last sieve rows, a bound using short differences, and a subset of size at most \(2^k\) preserving every covering assignment for k remaining moduli. The last result specializes the Hamming-ball Helly theorem of Alon, Jin, and Sudakov. |
| [CollisionEnergy.lean](moments/CollisionEnergy.lean), [IntegerCapacity.lean](moments/IntegerCapacity.lean) | Second-moment and integer bounds on the mass removed by the chosen residue classes. |
| [CentredDisplacement.lean](centres/CentredDisplacement.lean) | An exceptional modulus distinguishing the two sites \(c-d,c+d\) cannot hit both. If all other moduli divide precisely one of c and d, one of the sites avoids every modulus. |
| [CertificateOnly.lean](independent-check/CertificateOnly.lean) | Independent closed verification of the thirty numerical upper certificates for `Y 29`, with an empty axiom report. |

The value at 29 is known from prior primorial Jacobsthal computations. The bit-mask program also reproduces the boundaries at prime cutoffs 23, 31, 37, 41, and 43. The general search theorem proves the mathematical recurrence; the Python program is independently tested. [Ziller and Morack](https://arxiv.org/abs/1611.03310) · [Python replay](replay.log) · [Row-span attribution](analytic/ROW_BASIS.md)

## What the analytic arguments establish

A centre c of an interval gives trial sites c+dt. The [displacement lemma](centres/README.md) bounds the number of units among those sites by charging each omitted prime the largest number of multipliers in any one of its residue classes. The [window-count paper](centres/certified-window-count.md) proves a sharp limitation when c and the trial sites lie in the interval and all multiplier prime factors divide d. Among starts modulo the primorial, the fraction accounted for by that test at any fixed polynomial length \(H=\lfloor x^C\rfloor\) is \(\exp(-x+o(x))\). The paper also gives matching upper and lower bounds for the logarithm of the logarithm of the number of certified starts. These are paper proofs. In the finite control at x=11 and H=8, exhaustive enumeration certifies 894 of 2,310 starts while 2,206 contain a coprime site. [Enumeration](centres/centre_count.py) · [Output](centres/centre-count.log) · [Multiplier counts](centres/multiplier-count.log)

The [short-window paper](analytic/SHORT_WINDOWS.md) classifies the final two-prime obstructions. The [energy analysis](moments/energy-barrier.md) identifies a separate failure of a test that sums uncapped, individual integer second-moment bounds. Its conclusion is specific to the uncapped test. The [reduction audit](reduction-audit.md) identifies the live obligations and the results already available in other authors’ work.

## Outstanding uniform estimate

After fixing all earlier residue classes, keep the two largest primes p and q. Every surviving site gives an edge joining its residue modulo p to its residue modulo q. One concrete sufficient route is to show that every earlier profile at the conjectured interval length leaves either three pairwise disjoint edges or two same-side vertices each joined to at least two distinct neighbors. The classification proves that one of these configurations is necessary and sufficient for the last two rows to fail. Establishing their presence uniformly is the open step. At diameter H with \(2H<pq\), a four-cycle forces an exact integer parallelogram, giving an additional constraint on its positions. A useful estimate would exploit the actual simultaneous congruences among several surviving sites. The first-moment, separate uncapped collision and in-window smooth-displacement arguments on this branch have explicit limitations.
