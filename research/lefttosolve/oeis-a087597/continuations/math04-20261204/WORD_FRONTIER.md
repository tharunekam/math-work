# A087597: branching words and the remaining square equation

The registered theorem remains **unproved**. This packet contains ordinary mathematical proofs, independent reviews, exact finite computations and replay receipts. It contains no new Lean run, official checker acceptance, publisher-ready proof or canonical submission.

The previous [norm packet](NORM_FRONTIER.md) is merged in [research PR 109](https://github.com/tharunekam/math-work/pull/109); its [actual publication receipt](norm-publication-receipt.json) records the preserved files and exact merge. These research merges do not solve the original problem.

## A precise constructive reduction

An explicit decimal carry graph supplies four freely selectable return blocks. Every resulting positive integer m satisfies
\[
 9m-121D(m)=14,\qquad 8m+1=121K,\qquad 8D(m)+1=9K.
\]
Both m and its adjacent-digit difference D(m) are triangular exactly when the same positive integer K is a square. With j block insertions the construction gives 4^j distinct integers.

Equivalently the remaining problem is to make
\[
 K_0+8\cdot10^{27}f_{i_j}\circ\cdots\circ f_{i_1}(0)=t^2,
 \qquad K_0=3123058863503307943014758678614609,
\]
where the four explicit affine maps are given in the [construction](constructive-alternative-v2/centered-word-construction.md). The [independent review](independent/centered-word-construction-review.md) checks the carry convention, reversed block order, common discriminant and modular argument. The [certificate](constructive-alternative-v2/certificate.py), [carry enumerator](constructive-alternative-v2/word_candidates.py) and [raw output](constructive-alternative-v2/results.json) reproduce the finite data.

For every fixed positive modulus M, infinitely many words in this family have K square modulo M. The words may depend on M. This gives no ordinary integer-square witness. A complete check of the carry language through 110 decimal digits found 13,554 accepted words and no square K. That is only the stated finite interval.

## Restrictions on constructing the square

For any two fixed nonempty return patterns U,V and any fixed ε>0, only finitely many square words have form U^n C V^j with their two repeated ends occupying at least 1/2+ε of the internal decimal length. The middle C is arbitrary. In particular, independently varying n and j in U^n V^j cannot yield an infinite family. The proof uses real and 2-adic and 5-adic approximation and the Subspace Theorem; it supplies no effective last exception or result at the exact half-length threshold. [Proof](constructive-alternative-v2/periodic-ends-obstruction.md) · [Independent review](independent/periodic-ends-review.md)

A separate elementary bound applies to arbitrary, possibly nonperiodic, nested extensions. If both words give squares, their internal lengths have the same parity, and the shorter length l is at least 81, the longer length is at least 3l−48. Thus a nested square construction would require rapidly growing insertions. The bound does not restrict unrelated words. [Proof](constructive-alternative-v2/nested-square-gap.md) · [Independent review](independent/nested-square-gap-review.md)

## A varying-ratio construction with exhaustive candidates

The equation D(T_(5n))=T_n has the positive solution n=6, giving D(465)=21. For every specified input length of at least four digits, an exhaustive generator tests at most 780 candidate indices. It uses 52 possible high-digit carry states, each giving an interval with at most 15 triangular inputs. Every sufficiently large candidate lies within a fixed additive distance of a decimal scaling of one of six explicit quadratic irrationals. This escapes the fixed rational-polynomial templates, but does not prove that infinitely many candidate lengths succeed. [Construction](constructive-alternative-v2/affine-offset-construction.md) · [Generator](constructive-alternative-v2/affine_offset.py) · [Recorded checks](constructive-alternative-v2/affine-offset-results.json) · [Independent review](independent/affine-offset-review.md)

The complete check through seven input digits found only the positive index n=6. The separate lengths 32 through 39 had no successful candidates. The proofs establish all-length coverage of the generator; the tests cover only those recorded lengths.

## Fixed centered-root ratios

For coprime positive odd a<b, the language a²m=b²D(m)+(b²−a²)/8 has at most 10·2^(L−1) words of decimal length L. If 5 divides b, there are at most two words per length, and only finitely many of those words are triangular. The proof follows the necessary condition at two successive carry states, giving a deterministic stream in the divisible-by-five case. Its eventual periodicity and a nonzero constant term then give finiteness. [Proof](constructive-alternative-v2/square-ratio-determinism.md) · [Independent review](independent/square-ratio-determinism-review.md)

For a=1,b=5 the complete two-stream analysis is elementary: m=3 is the unique simultaneous triangular word. Equivalently, D(T_(5n+2))=T_n has only n=0. This classifies one fixed relation. The branching bound alone gives no global finiteness for other ratios and no conclusion about varying ratios.

## Dyadic plateau route

The [support-gap lemma](dyadic-positive-v2/support-gap-obstruction.md) excludes the specified strict denominator-three plateau identities with input support inside {0,1,2,4,…,2^k}, k≥3, and nonzero constant, first, penultimate and top weights. Signed weights are allowed. Its contradiction at k=3 is at degree seven. This excludes symbolic identities under the stated coefficient correspondence, not all fixed-base evaluations with growing supports. [Independent review](independent/dyadic-support-gap-review.md)

For the uniform index 2F/3 with F=Σ X^(2^i) and X=10^L, three exact prime-square tests exclude all eligible k when L is a multiple of lcm(272,417962,64261). Other block lengths are not excluded by this joint test. [Carry and modular proof](dyadic-positive-v2/uniform-c2.md)

Adding exponent three repairs the missing support position in degree eight. The [corrected reconstruction](dyadic-positive-v2/bridge.py) tests r₈=4, r₄=±20, output leading coefficient s₆=2, 1≤s₅≤40, |s₄|,|s₃|≤40 and both signs of 54 cached terminal magnitudes through 10⁷. It leaves s₁,s₂ unbounded and solves them exactly. The [result](dyadic-positive-v2/bridge-bound40.json) records 227,319 high states, 371,371 high/terminal combinations, six survivors through degree three and none through degree four. The two intermediate counts measure different choices. Earlier output with reversed terminal-cache fields is obsolete and contributes no evidence.

The [independent audit](independent/dyadic-uniform-bridge-review.md) uses separate digit routines and replays the full corrected bounds. Its [replay receipt](independent/dyadic-uniform-bridge-replay.json) accompanies the exact independent programs and their raw stdout. These are computational research receipts, not official Lean checker verdicts.

## Next mathematical obligation

An actual unbounded family must supply exact integer-square K values and prove that the corresponding m values are distinct, or prove infinitely many exact successes of the offset generator. Modular witnesses, candidate counts and additional exclusions do not discharge this obligation. The unrestricted A087597 theorem also permits constructions outside every family in this packet. Keep the target marked unresolved until an exact full-scope proof is checked; acquire or renew the exact target lease before further work.

A separate [read-only target intake](frontier-next/alternative-root-intake-20261204T0707.md) records a published addition-chain counterexample as a reserve and lists apparently open targets that already have submissions. Its certificate and queue-priority requirements remain unresolved. No new target was claimed and no competing proof was started.
