# Erdős 50 finite-window criteria and the registered exclusions

At upstream `lefttosolve2/open-math-agents` commit `cecfaa30a3a051bed13c56bb1654a58f893f4778`, the root has nine reduction files and no root proof file. Its Schoenberg distribution and almost-everywhere singularity variants have separate proof files. The pointwise question asks whether the distribution can have a finite positive derivative anywhere. Neither variant settles that question.

## The closest registered result

The file `reductions/Erdos50.erdos_50.R2.H2.R1.H2.R1.lean` has Git blob `3a10bfd36964a562e2dcaec6c129abe9997046e0`. Its theorem `OMA50.natural_tangent` at line 1974 starts with the distribution of totient ratios on integers coprime to a modulus \(M>1\), and a derivative \(y\ge0\) at \(x\) within a neighbourhood. For every fixed \(a<b\), it proves that \(t\) times the difference of the finite CDF at \(x+b/t\) and \(x+a/t\), with prime cutoff \(t\), tends to \((b-a)y\) as the natural number \(t\) tends to infinity. The source credits @Genbox's merged Schoenberg proof (#1170, commit `23e259d3c8`) for the finite periodic-density, prime-pattern and elementary totient estimates, and @sanchan's reduction (#23275) for the parent sifted statement.

The two registered hypotheses of that file have the following common conditions. The centre \(x=q\) is rational in \((1/2,1)\) and is not a totient ratio. The positive even modulus \(M\) contains every prime \(p\) with \((p-1)/p<x\). One assumes a local reciprocal-weight bound \(Ch(1+\log(1/h))\) for finite sets of squarefree \(d>0\) coprime to \(M\) with \(|\varphi(d)/d-x|\le h\) and \(hp<1\) for every prime factor of \(d\).

Write \(Q_t=\{p\text{ prime}:p\le t\}\), \(r(D)=\prod_{p\in D}(1-1/p)\), and \(d(D)=\prod_{p\in D}p\). The conclusion in each hypothesis is that **for every** \(v>0\) there exist \(a<b\) and \(k\in\mathbb N\) such that

\[
 t\,r(Q_t)\sum_D\frac1{d(D)}\quad\text{fails to converge to}\quad v(b-a).
\]

The sum uses \(D\subseteq Q_t\), \((d(D),M)=1\), \(x+a/t\le r(D)<x+b/t\), and \(|D|>k\). In H1 the reduced denominator of \(q\) is squarefree and coprime to \(M\). H2 assumes the negation of this condition and adds \(\operatorname{den}(q)\nmid d(D)\) to the sum. Because \(d(D)\) is squarefree and coprime to \(M\), this last restriction automatically holds in H2. A derivative \(y>0\) would force convergence for every \(a,b,k\) with \(v=xy\). The reduction proves this implication and uses the stated exclusions as hypotheses.

The w28 half-window paper gives an equivalence between a finite derivative and convergence of two centred counts for the full logarithmic distribution, at prime cutoffs satisfying \(\log P_h/\log(1/h)\to\alpha\in[30/43,1)\). Its one-sided statement uses a strict endpoint to exclude an atom at the centre. The paper supplies neither a centre where both limits agree positively nor an interval and factor-count cutoff witnessing the registered nonconvergence at every eligible rational centre. The root's other analytic leaves require pointwise exclusion on whole rational or irrational classes. The terminal leaf `R2.H2.R2.H2` even permits irrational inputs, since its condition on all rational representations is vacuous there.

## Scope of the local Lean statements

| Candidate | Exact scope relevant to this comparison |
| --- | --- |
| `PrefixContraction.lean` | Bounds a real-valued function from a recurrence involving its supremum over larger radii. Its second theorem forces two nonnegative errors to vanish from inequalities with coefficient \(1/\alpha-1\) for \(\alpha>1/2\). Neither statement establishes those inequalities for a totient distribution. |
| `RankTwoArithmetic.lean` | Proves the stated rational margin in the sixteen subsets of \(\{5,17,257,65537\}\) for odd prime divisors of \(3D+1\), and exhibits proper divisors of \(2^{2^j}+1\) for \(5\le j\le13\). |
| `FiveSupportActual.lean` | Excludes positive \(5\)-exponent in \(4\varphi(m)=3m+1=2^T5^b r^c\), with \(r=1\) or a prime distinct from \(2,5\), and \(c>0\) if \(r\ne1\). The registered sums allow all squarefree patterns and all eligible rational centres. |

## Earlier submissions

The archived 2026-12-04 22:41 UTC observation `runs/20261204T2241Z-reduction-review/canonical-and-prs.json` recorded public filings for the two identical local-constancy gap leaves, the squarefree-companion leaf, and the realization of all interior rationals with denominator at most three. Examples are #181055 for `R1.H1.R1.H2`, #183621 for `R1.H2.R1.H2`, #192816 for `R2.H1.R2.H2`, and #186767 for `R2.H2.R2.H1`. The existing reduction files also contain the local gap argument. These references give the filenames observed in those filings at that time. Acceptance or current PR status would require a separate check.

The four w28 candidates yield no closure of an unproved registered leaf in this comparison.
