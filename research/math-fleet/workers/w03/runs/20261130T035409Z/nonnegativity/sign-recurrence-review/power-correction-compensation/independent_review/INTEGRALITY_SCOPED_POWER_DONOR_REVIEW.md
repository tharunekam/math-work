# Scoped review of the balanced-semiprime donor packet

## Verdict and contribution disclosure

**PASS for the exact source binding, normalization, local moments, donor
multiplicities, disjointness, and scope examined here.** No mathematical
blocker was found. This is a scoped review, not an independent
whole-theorem approval.

The reviewer, /root/integrality_review, contributed the finite
positive-constant route, the gap-two boundary, and preliminary
partition-formula checks during derivation. Those contributions are not
independent final evidence. The noncontributor /root/coordinator_adapter
has separately reviewed the complete theorem, including the A=1024
certificate and universal endpoint estimate. This review does not
replay that constant or execute the author checker.

The result pays one fixed-cycle component of a marked loss. It does
not pay the complete marker or prove full coefficient nonnegativity.
The infinite negative family concerns one dilation summand. There is
no Lean or novelty claim.

## Frozen source binding

The repository is tharunekam/open-math-agents. The source report,
POWER_CORRECTION_DONOR_BLOCK.md, has 15040 bytes and SHA256
b25046c9f5cc506765c4e009b90643274f5810bfd029a88858b49b11655c8a9c.
Its MANIFEST.json has SHA256
432fd309e2107c64cea70c4ca5823c50fa37ff6ac6a313910173bb9a83da1007.

The manifest binds the author checker and result, the degree-complete
U/V proof and degree-77 conditional value, the revised marked-one
identity, and the actual-cutoff compensation proof. The accompanying
scoped checker verifies all seven file bindings. The input proofs are
published in the same-repository checkpoint
b08702192719d7539f333f5aa3bb0af4f3ea2413.
No author file or prior input was changed.

## 1. Complete normalization and the semiprime formula

The source uses
\[
M_n=n\prod_{\ell\le n}\ell,\quad D_n=\prod_{\ell\le n}(1+1/\ell),
\qquad e_n=D_n^{-1}\sum_{d\mid M_n}[x^n]H_d/d,
\]
where \(H_d=(C_d+C_d^{-1})/2-1\) and \(C_1=1-x\).
The squarefree and full means retain the same prime normalizer.
Restricting to squarefree divisors is not a renormalization.

The bound simultaneous dilation identity gives
\[
e_n=\sum_{a\mid n}
\frac{h_{n/a}[\operatorname{rad}(a)]}
{a\prod_{\ell\mid a}(\ell+1)}.
\]
For odd primes \(p<q<2p\), the four terms at \(n=pq\)
give exactly
\[
e_{pq}=h_{pq}+\frac{e_q}{p(p+1)}
 +\frac{e_p}{q(q+1)}-\frac{W_{q-p+1}}{(p+1)^2}.
\]
Here \(e_p=h_p\); forcing \(q\) at degree \(p\) is inert;
the degree-one term vanishes; and
\(h_q[\{p\}]=e_q-pW_{q-p+1}/(p+1)\).
The full signed channel is \(t_k=-W_{k+1}\), not the
odd-prime-only channel. Hence no additional factor \(1/3\)
belongs in this formula. No sign of the complete marker or prime
coefficients is assumed.

For the even gap \(r=q-p\), the sole length-r partition of
r+1 is \((2,1^{r-1})\). Its moment is \(1/3\), its marker
is \(r-1\), and its cycle denominator is \(2(r-1)!\).
Therefore
\[
W_{r,r+1}=1/[6(r-2)!],\qquad
L_{p,r}=1/[6(p+1)^2(r-2)!].
\]
This is one fixed-cycle component, not the complete \(W_{r+1}\).

## 2. The source and its actual power correction

For \(r\ge4\), the hypotheses imply \(p\ge7\) and
\(r\le p-1\). In
\(\lambda=(p^2,2p,p^{[r-2]})\), the bracketed exponent
denotes repeated parts. Its denominator is
\(2p^{r+1}(r-2)!\). Its local factor at two is \(1/3\).
With \(S=p+(p-1)^r\), the squarefree p factor is \(S/(p+1)\).
The p-squared branch adds
\[
-\frac{(p-1)p^{r-1}}{p+1},
\]
since one Ramanujan factor is \(p(p-1)\), the other r-1
factors are \(-p\), and both the divisor weight \(p^{-2}\)
and normalizer \(1+1/p\) are retained.
The q-squared branch vanishes and other primes normalize to one.

Thus both reported weights have the correct denominator, and the
actual numerator
\[
p-(p-1)\{p^{r-1}-(p-1)^{r-1}\}
\]
is strictly negative. The difference in braces is at least
\(3(p-1)^2\). The exact correction is
\(-(1-p^{-2})L_{p,r}\). Paying L itself is stronger.
The report correctly distinguishes the squarefree donor comparison
from positivity after applying the actual correction; it does not
borrow the extra matching positive \(L/p^2\) term silently.

## 3. Positive refinements and disjointness

The proposed donor
\[
\rho_a=(pa,p(p-a),a,p-a,2p,p^{[r-3]}),\quad1\le a<p/2,
\]
has total pq and even length r+2. Its gcd is one, so every
nonsquarefree divisor product vanishes: actual and squarefree
weights are equal. There are exactly three even parts and r
p-divisible parts. Every other odd prime dividing a(p-a)
occurs in exactly two new parts and none of the retained
background parts. Its positive factor is
\((\ell^2-\ell+1)/(\ell+1)\).
That background restriction is specific to this family and must
not be assumed for arbitrary marked partitions.

The denominator is exactly
\[
2p^r a^2(p-a)^2(r-3)!\,c_a,\quad
c_1=r-2,\ c_2=2,\ c_a=1\ (a\ge3).
\]
The first collision merges pa into the retained p's; the
second duplicates 2p. There are no others for p>=7.
Consequently the stated ratio
\[
\frac{w(\rho_a)}{s_{p,r}}=
\frac{p(r-2)K(a(p-a))}{a^2(p-a)^2c_a}>0
\]
is correct.

The largest part p(p-a)>p-squared/2 determines a and
exceeds 2p. Thus donors are distinct and none contains
the source's p-squared part. The balanced semiprime
factorization fixes p uniquely. No allocation across other
negative sources is asserted; such an allocation needs a new
proof. All prime parts in this block are at most p<pq/2,
so there is no reuse of upper-half-prime-part donor blocks.

## 4. Universal estimate: scope of this review

The deficit relative to the squarefree source is precisely
\[
\frac{L_{p,r}}{s_{p,r}}-1
=\frac{p^{r+1}}{(p+1)(p+(p-1)^r)}-1.
\]
The report's convex comparison with \((2r-3)/p\)
and endpoint arithmetic are internally consistent. The
threshold p>=2049 ensures all 1024 donors obey a<p/2.
The gap-two case is separated correctly and uses the
squarefree source when comparing with L.

Because of the derivation contributions disclosed above, this
review does not supply independent approval of the positive-constant
method or twin boundary. It does not recompute A=1024, optimize
the cutoff, or run the author program. The coordinator's
noncontributor review supplies independent validation of those
portions and of the whole universal block theorem.

## 5. Narrow exact arithmetic and the negative family

The accompanying checker uses prime-local Ramanujan moments,
separate from the author's literal divisor-sum implementation.
It evaluates only the four predefined partitions at degree 77,
without partition enumeration or a coefficient range scan.

The source has squarefree weight 1303/1613472 and actual
weight -755/1613472. The three donor/source ratios are
49/144, 49/200, and 49/288, with sum 1813/2400.
For L=1/768 the two balances are
\[
s+\sum w(\rho_a)-L=447439/3872332800>0,\qquad
w(\lambda)+\sum w(\rho_a)=550339/3872332800>0.
\]
Their difference is L/49. The reduced moment moduli 210
and 1470 are exact for these four tuples: their prime support
is contained in {2,3,5,7}, the extra 11-squared branch
vanishes, and all other cutoff primes normalize to one.
This reduction is not substituted into a whole coefficient.

The bound input gives \(h_{11}[\{7\}]=-1/12\).
For every integer k>=1, the single dilation a=7^k
at n=11*7^k therefore contributes
\[
\frac{-1/12}{8\cdot7^k}=-\frac1{96\cdot7^k}<0.
\]
The k>=1 restriction is essential; a=1 forces no prime.
This statement concerns one whole dilation summand, not a
single divisor coefficient, the total correction, or full e_n.

## Verification limits

The source bindings and narrow arithmetic pass. There was no
author-script execution, A=1024 replay, full degree-77
recomputation, larger coefficient scan, remote write, or Lean
invocation. Other marked components, other partitions, and the
remaining terms of the semiprime formula remain uncontrolled
by this packet.
