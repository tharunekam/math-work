# Independent review of centered-component allocation

**PASS, with no correction required.** This review binds the frozen report SHA256 `74cdd21429dbd115ee8357485d9207cd8f0ba991e9bcee85480bca6da908218b` and manifest `0cc4cde75be9a9702c08dc36014d21bb62903b1280e8349b7a01a6625f948584`.

Reviewer: **github_triage**, independent noncontributor to this theorem and its derivation. Scope: ordinary formal-series mathematics and small exact checks in **tharunekam/open-math-agents**. No Lean or native verification is claimed. The author files and their input provenance were read and hash-checked without modification.

## Repeated-component formula and universal negative family

The grouping is exact: expanding in centered support indices partitions all tuples into one repeated index and genuinely mixed tuples. It does not assume independence of overlapping supports.

At degree \(3e\), centered orders four and higher cannot contribute. The variance term contributes \(e\rho(e)^2h_e/4\); the cubic term contributes \(\mu(e)e\varphi(e)\rho(e)^3/24\). The degree-\(3e\) term of \(F_e^2\) is killed by the zero constant of \(\sinh(\ell/2)\). This gives the stated formula.

The coefficientwise positive-series comparison \(h_e\le c_e/2\) is valid. The central-binomial bound \(c_e\le(2e-1)^{-1/2}\) follows by the stated induction. For primes, the two small exact cases and the uniform \(p\ge7\) bound cover every odd prime. For a composite negative-Möbius support there are at least three distinct odd primes; the product bound from \(3,5,7\), together with \(\sqrt6<\sqrt{105}/4\), is strict. Thus every stated negative-Möbius support is covered, including mixed-prime supports.

## Fixed multiplier and deterministic-budget impossibility

The exact ratio and limit hold:
\[
B_p/V_p\ge\sqrt p/6,\qquad p(B_p-CV_p)\longrightarrow1/24
\]
for every fixed finite \(C\ge0\). Therefore the nonnegative unpaid deficits have divergent total mass over odd primes.

The deterministic baseline has finite mass. The prime-two Euler factor is \(2\), each odd-prime factor is \(p^2/(p^2-1)\), and hence \(\ell(1)=3\zeta(2)/2<3\). The positive Taylor series of sinh justifies
\[
\sum_n(A_0)_n=2\sinh(\ell(1)/2)<\infty.
\]
Summing the proposed nonnegative disjoint allocations contradicts these two masses, even when baseline mass is allowed to move across degrees.

This argument has a finite-cutoff interpretation: for any fixed \(C\), some finite collection of prime deficits already exceeds the entire limiting baseline mass. Choose a finite cutoff containing their degrees \(3p\); all those coefficients are then stable. The theorem does not postulate an infinite random squarefree integer or exchange signed expected series.

The claimed \(F_e(1)=\ell(1)/e^2\) is also exact. At each odd \(p\mid e\), requiring a positive exponent replaces \(p^2/(p^2-1)\) by \(1/(p^2-1)\), a ratio \(p^{-2}\). Consequently the full nonnegative variance series has infinite total mass. **The argument therefore does not rule out payments from other supports' variance or higher positive terms.**

## Complete mixed remainder through the one declared cutoff

The support-exhaustion proof is valid. A mixed nonzero third moment requires support degree at least \(3+5+15=23\). For higher orders through degree19, the only contributing leading multisets are
\[
(3,3,5,5),\qquad(3,3,3,5,5).
\]
The even-order term also needs one degree from \(A_0\); nonleading \(F_3\) or \(F_5\) corrections cannot contribute at17 or19. This includes all actual cutoff primes and mixed supports, rather than silently dropping them.

An independent compact checker uses explicit Taylor terms, two-state scalar moments and support-multiset exhaustion at **cutoff19 only**. It does not import or execute the author checker. It reproduced
\[
h_3=1/16,\quad h_5=29/768,\quad
[x^9]J_3=-1/1024,\quad[x^{15}]J_5=-845/331776,
\]
and
\[
K_{17}=5/12288,\qquad
K_{19}=5/98304-5/73728=-5/294912.
\]
The odd witness degrees have prime-two multiplier one. No complete first-row coefficient, coefficient range, or full catalogue average was computed.

## Accepted conclusion

The packet disproves three specific shortcuts: positivity of every resummed repeated-component group; payment by a fixed own-variance multiplier plus disjoint deterministic baseline; and a nonnegative complete mixed remainder. It does not prove or refute general first-row or catalogue nonnegativity, and it leaves cross-support compensation as an explicit obligation.

The accompanying JSON records every source/checker/result identity and the bounded independent check. No remote access, native job, author-source edit, or additional search was performed.
