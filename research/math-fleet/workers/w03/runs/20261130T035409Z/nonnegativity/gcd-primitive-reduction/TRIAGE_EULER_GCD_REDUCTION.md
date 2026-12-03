# Exact gcd-primitive regrouping of the ordinary Euler expansion

Author: `/root/github_triage`. Repository: `tharunekam/open-math-agents` only. Status: ordinary mathematical derivation, pending independent review. No universal positivity, historical novelty, or Lean claim is made.

## Input and definitions

This note uses the already established ordinary Euler-partition contribution formula in [LOG_MOMENT_REDUCTION.md, §7.1](../LOG_MOMENT_REDUCTION.md), SHA256 `6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f`. It does not repackage that formula or the support/lcm obstructions in §7 as new results.

For a nonempty ordinary partition $\lambda$ with occupied part set $S$, multiplicities $m_e$, support gcd $G$, and support lcm $L$, put $D=L/G$. Define $f_\epsilon(m)=[y^m](1-y)^\epsilon$ and

$$A_\lambda(L)=\prod_{e\in S}f_{\mu(L/e)}(m_e)+\prod_{e\in S}f_{-\mu(L/e)}(m_e).$$

The normalized contribution is

$$w(\lambda)=\begin{cases}\displaystyle\frac{A_\lambda(L)}{2G\prod_{p\mid D}(p+1)},&D\text{ squarefree},\\0,&D\text{ not squarefree}.\end{cases}$$

For $n\ge2$, the exact normalized coefficient is $e_n=\sum_{\lambda\vdash n}w(\lambda)$. Set $e_1=0$: the sole partition $(1)$ has $A_{(1)}(1)=-1+1=0$, so the same sum convention holds at one. Let

$$P_n=\sum_{\substack{\lambda\vdash n\\\gcd(S)=1}}w(\lambda),\qquad n\ge1.$$

This is a group in the ordinary Euler expansion. It includes every partition length and every occupied support with gcd one.

## Exact scaling and divisor identities

**Scaling lemma.** If $h\ge1$ and $h\lambda$ multiplies each part by $h$, then

$$w(h\lambda)=\frac1h w(\lambda).$$

Indeed, $L$ and $G$ both multiply by $h$, while $D=L/G$, the multiplicities, and every quotient $(hL)/(he)=L/e$ remain unchanged. Thus the squarefree condition and $A_\lambda$ are unchanged, and the sole new factor in the denominator is $h$. The statement also holds when the contribution vanishes.

Every partition of $n$ with support gcd $g$ is uniquely $g\lambda$ for a gcd-one partition of $n/g$. Consequently

$$\boxed{e_n=\sum_{g\mid n}\frac{P_{n/g}}g,\qquad P_n=\sum_{g\mid n}\frac{\mu(g)}g e_{n/g}.}$$

The inverse follows by applying ordinary divisor Möbius inversion to $ne_n=\sum_{d\mid n}dP_d$. Equivalently, as formal series of positive degree,

$$E(x)=\sum_{g\ge1}\frac1g P(x^g),\qquad P(x)=\sum_{g\ge1}\frac{\mu(g)}g E(x^g).$$

Each coefficient contains finitely many divisors, so there is no convergence assumption.

More generally, for any $h\mid n$, the **entire** ordinary Euler-partition group whose parts are all divisible by $h$ equals

$$\boxed{\sum_{\substack{\lambda\vdash n\\h\mid e\ (e\in S)}}w(\lambda)=\frac1h e_{n/h}.}$$

This uses the bijection with all partitions of $n/h$, not only the primitive ones.

## What this does and does not reduce

Nonnegativity of every $P_n$ would suffice for nonnegativity of every $e_n$, because the divisor weights above are positive. No sign of $P_n$ has been proved here. At a prime index $p$, the formula is simply $P_p=e_p$, so it does not bypass the prime-index sign obligation. Negative individual Euler supports and fixed support-lcm groups remain compatible with a positive complete primitive group.

The ordinary Euler group is different from a logarithmic cycle-count group. For example, at degree 14, the ordinary Euler group with all parts even is $e_7/2=1/36$. The already recorded logarithmic all-even block is $-25/9216$ in [TWO_ADIC_TRANSFER.md](https://github.com/tharunekam/open-math-agents/blob/a667ae3ec8ec9390d0f9b71c131f06483d52a6eb/research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity/sign-recurrence-review/inputs/TWO_ADIC_TRANSFER.md). The two expansions assign contributions differently; these values do not contradict one another.

## Bounded existing-data checks

[TRIAGE_verify_gcd_reduction.py](TRIAGE_verify_gcd_reduction.py) reuses only the existing degree-2-through-32 totals in [GROUPED_PROBE.json](https://github.com/tharunekam/open-math-agents/blob/a667ae3ec8ec9390d0f9b71c131f06483d52a6eb/research/math-fleet/workers/w03/runs/20261130T035409Z/nonnegativity/sign-recurrence-review/inputs/GROUPED_PROBE.json), SHA256 `543829e51368364580f58b1eb8d2d33b0be7c3ed0149de35b604a13fdad45398`. It divides each tabulated catalogue total by $n\prod_{p\le n}(p+1)$ before applying the Möbius transform. Every resulting $P_n$ in that existing finite table is positive; this is finite evidence only.

As a representation check, it separately enumerates the 135 ordinary partitions at the already-tabulated degree 14 using the literal Euler weight above. The gcd groups are

| Support gcd | Complete contribution |
|---|---:|
| 1 | $227/2016$ |
| 2 | $1/36$ |
| 7 | $1/14$ |
| 14 | $0$ |

Their sum is $61/288=e_{14}$. The result packet is [TRIAGE_GCD_EXACT_RESULT.json](TRIAGE_GCD_EXACT_RESULT.json). No new coefficient range, remote operation, or Lean run was used. The universal identities rest on scaling and divisor inversion, not on the finite checks.
