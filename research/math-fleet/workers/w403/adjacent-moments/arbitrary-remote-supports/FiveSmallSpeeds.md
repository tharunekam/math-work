# Five distinct small speeds on every positive collision ray

**Theorem.** A profile with four distinct positive velocities has a discrepant coefficient by degree \(4s_{\max}\), for all cardinalities, fixed bases and movable offsets. Consequently any nonconstant arithmetic ray of ordinary/exceptional moment equalities contains at least five different positive speeds in \([u,256u]\), where \(u\) is its least positive speed. A putative exactly-five-speed profile has primitive maximum at most 256.

The [primitive velocity bound and atomic coefficient argument](PrimitiveVelocityBound.md) leave 774 primitive four-speed spectra out of 635,376 possible four-subsets of \([1,64]\). Their reduction to that cube already follows from equality through degree \(4s_{\max}\): every relation needed in the determinant proof has degree at most \(4s_i\) for \(i<4\). The three earlier group obstructions have the same cutoff. This permits applying the argument to a truncated identity independently of terms at higher degrees.

### Modular certificates

For each remaining spectrum, the [three-speed normalization](FourSmallSpeeds.md) applies with four independent moving masks per side. Translate the parameter so the least ratio of moving offset to speed is \(\rho\in[0,1)\), and set \(F(g)=\lceil\rho g\rceil\). For the coefficients after dividing their degree-\(g\) terms by \(2^{F(g)}\), the shift for a selection with multiplicities \(k_i\) is \(\sum_i k_i F(s_i)-F(\sum_i k_i s_i)\). All shifts are nonnegative integers. Different velocities may have coincident normalized offsets.

At one-bit precision, pure singleton parity agrees in each velocity class, including when several classes have unit marks. At least one unit in a class with \(\rho s_i\in\mathbb Z\) is required. At precision \(h\), the high \(h\) bits of each of the ten masks give independent unknowns over \(\mathbb Z/2^h\mathbb Z\) for a necessary extension to precision \(2h\). The normalized coefficient columns again carry the extra weight \(2^{F(s)+F(g-s)-F(g)}\). The fixed class has \(s=0\).

The replay retains only the possible *parities of the ten high words* for the following one-bit extension. To see completeness, pick a pivot of least valuation \(\nu<h\) in the remaining matrix, swap its row and column into position, divide its odd unit and eliminate below it. All later entries in its row are divisible by \(2^\nu\). After dividing the pivot equation by \(2^\nu\), it specifies the pivot variable modulo \(2^{h-\nu}\), hence determines its parity from the free coordinates and later pivots. Every choice of parities of the free variables lifts through this upper triangular system, using integer representatives and backward substitution; the free higher multiples in a pivot variable are even. Column permutations restore the original mask order. Rejected systems carry a linear combination of the original rows whose right side has smaller valuation than all its coefficients, or already contain such an original row. Every retained system also has an explicitly substituted high-word solution.

| Quantity | Exact value |
|---|---:|
| Primitive spectra tested | 774 |
| Rational phases tested | 25,516 |
| Modular systems tested | 3,196,965 |
| Largest frontier | 101,120 |
| Highest closing precision | 46 bits |
| Unclosed phases | 0 |

The verifier independently compares all parity projections with brute force on 3,000 small systems, verifies 22,992 coefficients by direct subset expansion, and checks 11,496 high-word column predictions. The full original-row certificate computations use integer arithmetic. The larger cases use BigInt for the moment coefficients and reduce each linear system to its exact smaller modular ring.

Finally, take the least speed in an arbitrary positive ray. Its singleton subgroup needs an outside contribution by degree \(4u\). The two lowest-speed classes then need an outside contribution by degree at most \(4s_2\), and the same applies to the first three and first four. Thus \(s_5\le4^4u\). Applying the determinant bound at \(r=5,D=4\) gives the primitive maximum for a profile with exactly five speeds.

This is a mathematical restriction on @kamijyojapan's registered adjacent-support problem. Isolated numerical equalities and profiles with five or more speeds remain open. Earlier moment and triple contributions are due to @RoaringRagnar, @YizhiJiao and @jknollm.

[Exact verifier](verify-four-speeds.cjs) · [Per-spectrum results](four-speeds-check.json) · [Full per-phase counts](four-speed-phases.jsonl)
