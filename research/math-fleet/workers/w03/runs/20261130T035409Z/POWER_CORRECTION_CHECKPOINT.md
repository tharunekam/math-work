# One disjoint positive block for an actual prime-power loss

This checkpoint continues only `tharunekam/open-math-agents` from the [actual-cutoff checkpoint](ACTUAL_CUTOFF_CHECKPOINT.md), published at `b08702192719d7539f333f5aa3bb0af4f3ea2413`. The prior all-index integrality result and separately stated positivity results remain unchanged. The new theorem proves positivity of one explicit family of partition blocks at the prescribed catalogue modulus. It does not prove full-coefficient nonnegativity for that family.

## The designated component and its actual modulus

Let \(p<q<2p\) be odd primes, \(n=pq\), and \(r=q-p\). Retain all primes through \(n\), the full modulus \(M_n=n\prod_{\ell\le n}\ell\), and the normalizer \(D_n=\prod_{\ell\le n}(1+1/\ell)\). In particular, both \(p\) and \(q\) have exponent two in \(M_n\).

The reviewed conditional power accounting gives
\[
e_{pq}=h_{pq}+\frac{e_q}{p(p+1)}+\frac{e_p}{q(q+1)}
-\frac{W_{r+1}}{(p+1)^2}.
\]
Here \(h\) is the complete squarefree mean, and \(W\) is the full marked-one sum with prime two included. No sign of these complete quantities is assumed. The [donor-block theorem](nonnegativity/sign-recurrence-review/power-correction-compensation/POWER_CORRECTION_DONOR_BLOCK.md) pays only the even-length-\(r\) component
\[
W_{r,r+1}=\frac1{6(r-2)!},\qquad
L_{p,r}=\frac{W_{r,r+1}}{(p+1)^2}>0.
\]
All other even-length components of \(W_{r+1}\) remain unallocated.

## The squarefree comparison and the actual positive block

For \(r\ge4\), use the source partition
\[
\lambda=(p^2,2p,p^{r-2}),
\]
where the last exponent denotes repeated parts. Its squarefree contribution is
\[
s_{p,r}=\frac{p+(p-1)^r}{6(p+1)p^{r+1}(r-2)!}>0.
\]
Its actual full contribution is negative, with the exact correction
\[
w_{pq}(\lambda)=s_{p,r}-(1-p^{-2})L_{p,r}<0.
\]
This actual contribution must not be used as the positive squarefree reservoir.

For every balanced pair with \(p\ge2049\), the 1,024 refinements
\[
\rho_a=(pa,p(p-a),a,p-a,2p,p^{r-3}),\qquad1\le a\le1024,
\]
are distinct partitions of \(pq\), have even length \(r+2\), and have gcd one. Their actual and squarefree contributions are equal and strictly positive. With \(w\) denoting actual contributions, the theorem proves
\[
\boxed{s_{p,r}+\sum_{a=1}^{1024}w_{pq}(\rho_a)>L_{p,r}.}
\]
Combining this with the exact correction proves the separate actual-block result
\[
\boxed{w_{pq}(\lambda)+\sum_{a=1}^{1024}w_{pq}(\rho_a)
>\frac{L_{p,r}}{p^2}>0.}
\]

The gap-two boundary \(r=2\) needs no refinements or threshold. Its squarefree source satisfies
\[
s_{p,2}-L_{p,2}=\frac1{6p^3(p+1)^2}>0,
\]
while its actual contribution is \(1/[6p^3(p+1)]>0\). The latter is not claimed to exceed the designated loss. Together, these cases cover every balanced odd prime pair with smaller prime at least 2049. This is an infinite family, without a fixed-prime-gap conjecture.

## Exact weights and disjointness

The ratio of a refinement to the squarefree source is
\[
\frac{w_{pq}(\rho_a)}{s_{p,r}}
=\frac{p(r-2)K(a(p-a))}{a^2(p-a)^2c_a},
\quad
K(m)=\prod_{\substack{\ell\mid m\\\ell\text{ odd prime}}}
\frac{\ell^2-\ell+1}{\ell+1},
\]
with \(c_1=r-2\), \(c_2=2\), and \(c_a=1\) otherwise. The two exceptional factors account for repeated \(p\) and \(2p\) parts; ignoring them would give incorrect weights.

The gcd-one condition removes every nonsquarefree divisor product in a donor. Other required cutoff primes either occur with their exact local factors or normalize to one; they are not simply omitted. The largest donor part determines \(a\), so the allocation is disjoint within this block. Every possibly prime part is at most \(p<n/2\). Consequently these donors do not reuse the upper-half-prime-part blocks from the previous checkpoint. No allocation to additional negative source partitions is asserted.

One fixed positive auxiliary sum supplies the uniform estimate:
\[
T_{1024}=\frac18+\sum_{a=3}^{1024}\frac{K(a)}{a^2}
\ge\frac{2773519}{1000000}>2.
\]
The exact termwise floor sum and the convex endpoint inequalities prove the payment above. The threshold 2049 is sufficient and is not claimed optimal.

## A prescribed four-partition check and a distinct negative family

At the already studied degree \(77=7\cdot11\), all three available refinements give
\[
s_{7,4}+\sum_{a=1}^3w_{77}(\rho_a)-L_{7,4}
=\frac{447439}{3872332800}>0,
\]
\[
w_{77}(\lambda)+\sum_{a=1}^3w_{77}(\rho_a)
=\frac{550339}{3872332800}>0.
\]
Only these four prescribed partition moments were checked; no full coefficient or old fourth-order enumeration was repeated.

Separately, the already established conditional value \(h_{11}[\{7\}]=-1/12\) yields one negative actual dilation summand
\[
-\frac1{96\cdot7^k}
\quad\text{at }n=11\cdot7^k,\ a=7^k,\ k\ge1.
\]
This is one complete dilation term, not the total correction or the full coefficient. It reinforces the need for signed aggregate accounting.

## Independent verification and the remaining scope

The [full noncontributor review](nonnegativity/sign-recurrence-review/power-correction-compensation/independent_review/COORDINATOR_POWER_DONOR_REVIEW.md) verifies every normalization, multiplicity, disjointness argument, boundary case, and convex inequality. Its separate exact checker reconstructs all 1,022 positive constant terms by a smallest-prime-factor recurrence and evaluates the four moments using the closed prime-power Ramanujan formula over all 21 primes through 77. No author module is imported. The contributor's additional scoped review retains its contribution disclosure and is not presented as independent approval of the whole theorem.

This is an ordinary mathematical theorem with exact arithmetic evidence, not a new Lean receipt. The remaining marked components, other partition blocks, and the remaining terms in the semiprime identity are uncontrolled in general. No full-coefficient sign theorem, new positive interval, official catalogue closure, or novelty claim is made.
