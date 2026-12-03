# Independent review: marked-one bridge and shifted factorial markings

**Verdict: PASS for the revised marked-one bridge and the separately authored factorial-marker addendum.** The two requested wording corrections are satisfied, with all displayed mathematics unchanged. No further correction is required.

Reviewed [MARKED_ONE_BRIDGE.md](../MARKED_ONE_BRIDGE.md), SHA256 `32213c4e5268f90a47df09530f72c9ee91d2c7259b0c75fc04a6f7e2b0f1ac7c`, by `/root/coordinator_adapter`; revised manifest `0c09a1973d63fa80dc463954f13be3949c620b20968a821233e2b575ddfb2a22`. Also reviewed [SHIFTED_QUADRATIC_TAIL_ADDENDUM.md](../../marked-one-bridge/independent_review/SHIFTED_QUADRATIC_TAIL_ADDENDUM.md), SHA256 `529fa8e320d7bd8e15541cc811dabcdb7c437eaa747c040fad6311807e86918c`, by `/root/integrality_review`. Reviewer `/root/github_triage` authored neither source.

## 1. Marking, signs, and the prime-two factor

The marked logarithm really replaces its linear coefficient by $-\mu(d)u$. Differentiating with respect to this marker, not the series variable, gives $-tx$ times the twisted sinh average. At even cycle count the logarithmic signs cancel; grouping equal parts cancels the expansion's $r!$ and leaves $z_\lambda$. Thus the derivative multiplies a partition contribution by its number of ones, without an extra degree or factorial.

The append-one proof supplies a separate check. Odd-length logarithmic terms have a minus sign. Adding a one inserts $c_d(1)=\mu(d)$, while $z_\lambda=(m_1(\nu)+1)z_\nu$. Consequently $m_1(\lambda)/z_\lambda=1/z_\nu$ exactly. This is a marked sum, not merely a restriction to partitions containing a one.

The Möbius twist removes nonsquarefree divisors. Its odd-tuple local factor is the same $J_q$ as for the even tuple with an appended one. Restoring the prime two in the full moment gives $\alpha_n=(2+(-1)^n)/3$: the parity of the number of even parts equals the parity of the total degree when the length is even. The odd modulus contains every needed prime up to $n-1$, so stabilization proves $W_n=-\alpha_n\tau_{n-1}$. At $n=2$, this reads $1=-(-1)$; at $n=3$, the factor $1/3$ is necessary.

## 2. The exact polynomial shift at every cycle count

For length $r$ and excess $\delta$, a pattern with $s$ non-one parts has $r-s$ ones. One marking changes its denominator from $(r-s)!$ to $(r-s-1)!$, provided a one exists. At the integer argument $r-1$, $(r-1)_s$ vanishes for $s\ge r$. This simultaneously removes nonexistent patterns and the actual no-one stratum. No ones-present moment is assigned to a no-one partition, and no negative factorial is used.

Hence the bridge is valid even for $r\le\delta$. The polynomial is built from the original **even-moment** coefficients; its odd evaluation argument is not an odd-cycle component. The revised prose now attributes the prior $B$ coefficients correctly and introduces $P_\delta$ locally. This polynomial is also distinct from the scalar gcd-primitive sequence denoted $P_n$ in the separate Euler regrouping note.

## 3. General factorial markers and positivity

For $1\le h\le r$, a surviving factorial marker $(m_1)_h$ requires at least $h$ ones. Its contribution is $B_{\delta,s}/(r-s-h)!$. With $u=r-h\ge0$, the sum is exactly $P_\delta(u)/u!$, since $(u)_s=0$ for $s>u$. At $\delta=0$ the value is $1/(r-h)!$, including $h=r$; at $h=r$ and $\delta>0$ it is zero. The unrestricted argument requires $h\ge1$ and does not extend the unmarked identity to every $r$.

When $u\ge\delta\ge1$, the retained all-twos term is $\alpha_\delta/(2^\delta\delta!(u-\delta)!)$. The previously reviewed absolute stratum bound applies to these same even-moment coefficients. Negative weights require deficit $j\ge3$, and division by the retained term yields a tail bounded by $\sum_{j\ge3}y_h^j/j!$, with $y_h=8\delta(\delta-1)/(3(u-\delta+1))$. Under the stated threshold, $y_h\le3/2$, so the first term and ratio bounds $9/16$ and $3/8$ leave at least one tenth of the retained positive term.

This proof works at $u=\delta$ and at odd $u$; evenness belongs to the original cycle count, not to the polynomial evaluation. The convenient sufficient condition $r\ge h+2\delta^2$ and the stated single-marker specialization are valid. No optimization of that convenient condition is needed for correctness.

## 4. Exact preservation and remaining scope

The archived original source remains byte-identical at SHA256 `885f212b9349236c9ea4cc3089fb2380fc3bf60037beb2e040fd7c18e9b71077`, with its original manifest and binding. Applying exactly the five recorded prose replacements reconstructs the revised source, and every displayed mathematical block is byte-identical. Thus the earlier independent review remains reproducible.

I inspected the existing targeted edge checker and its recorded result, including the full prime-two boundary and $r\le\delta$ cases, without rerunning it or broadening its fixtures. The general proof above does not rely on finite numerical coverage. All packet hashes and archives were checked. No author file was modified, no remote write or Lean run occurred.

The results supply exact accounting and positive marked components in the stated region. They do not establish the sign of the complete marked sum, the universal quarter comparison, full catalogue nonnegativity, or its global historical status.
