# Four-column obstruction and quantitative packing

Lean 4.33.1 checked the four-column obstruction, the cubic Sauer bound and the link-cover theorem at revision `f099887`. At `db22c6e` the kernel also checked the pivot count, dyadic landmark decay, balanced denominator and parameter-conditional repair theorem. The Windows run at `64cee04` also checked the exact label count and sharp landmark parameters. The registered H2 proof uses the original packing specialization. [Link-cover receipt](../receipts/47569132844/result.json) · [Windows module audit](../receipts/47623570610/quantitative-closure.json) · [Linux module audit](../receipts/47596330639/quantitative-closure.json)

## Shattering threshold

The direct graph argument excludes every shattered set of four columns. Its neighborhood VC dimension bound is therefore three. The parameter passed to uniform_parameters is the forbidden shattering size.

| Quantity | Registered packing specialization | Four-column specialization |
| --- | --- | --- |
| Forbidden shattering size | 252 | 4 |
| Sauer bound on \(q\) sampled columns | \(\sum_{i=0}^{251}\binom qi\) | \(1+q+\binom q2+\binom q3\) |
| Row count in the existing generic constructor | \(q^{253}\) | \(q^5\) |

For the new threshold, the exact Sauer bound is
\[
S(q)=1+q+\binom q2+\binom q3=\frac{q^3+5q+6}{6}.
\]
The integer choice
\[
m=S(q)+1=\frac{q^3+5q+12}{6}
\]
satisfies the strict Sauer inequality and, for \(q\ge2\), satisfies \(m\le q^3\).

## An explicit uniform sample size

Let \(0<\rho\le1\), and define positive integers
\[
B=\lceil1/\rho\rceil,\qquad
L=\lceil\log_2 B\rceil+4,\qquad
q=16BL.
\]
Then \(L\ge4\), \(q\ge64\), \(B\le2^{L-4}\), and \(L^2\le2^L\).

Bernoulli's inequality gives
\[
(1-1/B)^B\le\tfrac12.
\]
For \(B=1\) the left side is zero. For \(B>1\), apply Bernoulli to
\[
\left(1+\frac1{B-1}\right)^B
\ge1+\frac B{B-1}>2
\]
and invert. Since \(\rho\ge1/B\), it follows that
\[
(1-\rho)^q\le2^{-16L}.
\]

These choices also give
\[
q^6=2^{24}B^6L^6\le2^{9L},\qquad
q^{10}=2^{40}B^{10}L^{10}\le2^{15L}.
\]
Consequently the existing generic row choice \(m=q^5\) obeys
\[
m^2(1-\rho)^q\le2^{-L}<\tfrac12.
\]
The exact Sauer choice \(m=S(q)+1\le q^3\) obeys the stronger bound
\[
m^2(1-\rho)^q\le2^{-7L}<\tfrac12.
\]

For every integer \(n>0\) and \(d\le n\) with \(\rho n\le d\), the same parameters therefore satisfy
\[
2m^2(n-d)^q<n^q.
\]
This is the exact finite half-probability hypothesis used by uniform_half_parameters and joint_half_density. The sampled columns may repeat.

## Link-cover density

The checked theorem `W390Packing.approximate_link_covers_sharp` combines the four-column obstruction with witness counting and normalization. It gives
\[
\frac{|P|}{n}\le
\frac{2\delta(m+q+1)^4}{\rho^m},
\]
where \(P\) is the set of pivots whose links have no cover with fewer than \(m\) centers and fewer than \(d=\lceil\rho n\rceil\) uncovered rows.

Thus, for any \(\tau>0\), the choice
\[
\delta_{\mathrm{cover}}
=\frac{\tau\rho^m}{2(m+q+1)^4}
\]
ensures \(|P|\le\tau n\). This uses the same normalization from a bound of \(\delta_{\mathrm{cover}}\binom n4\) on one-edge four-sets in a tetrahedron-free uniform host.

With the exact Sauer row count,
\[
q=O\!\left(\rho^{-1}\log(1/\rho)\right),\qquad
m=O\!\left(\rho^{-3}\log^3(1/\rho)\right).
\]
For \(0<\tau\le1\), the exact identity
\[
\log\frac1{\delta_{\mathrm{cover}}}
=m\log\frac1\rho+4\log(m+q+1)+\log\frac2\tau
\]
yields
\[
\log\frac1{\delta_{\mathrm{cover}}}
=O\!\left(\rho^{-3}\log^4(1/\rho)+\log(1/\tau)\right)
\quad\text{as }\rho\downarrow0.
\]

For \(0<\varepsilon\le1\), the explicit landmark construction uses
\[
\gamma=\varepsilon/256,\qquad B_\gamma=\lceil256/\varepsilon\rceil,\qquad
T=\min\{t\in\mathbb N:2^t\ge\lceil128/\varepsilon\rceil\},\qquad
k=B_\gamma T,\qquad l=\lceil32/\varepsilon\rceil+1.
\]
Each block of \(B_\gamma\) samples reduces the surviving proportion by a factor of at least two. Thus
\((1-\gamma)^k\le2^{-T}\le\varepsilon/128<\varepsilon/64\).

Since \(2^t\) is integral, the condition defining \(T\) is equivalent to \(2^t\ge128/\varepsilon\). Hence
\[
T=\lceil\log_2(128/\varepsilon)\rceil,\qquad
k\le\frac{257}{\varepsilon}\bigl(1+\log_2(128/\varepsilon)\bigr),\qquad
l\le 34/\varepsilon .
\]
The bounds on \(k\) and \(l\) use \(B_\gamma\le256/\varepsilon+1\) and \(0<\varepsilon\le1\). The checked lemma `W390LandmarkDecay.sample_decay` expresses the same choice using `Nat.clog`. [Landmark source](../W390LandmarkDecay.lean)
Set
\[
\rho=\frac{\varepsilon}{32(3k+l+1)},\qquad
\tau=\frac1{8(k+l+1)},\qquad
\delta_{\mathrm{approx}}
=\min\left(\delta_{\mathrm{cover}},\frac{\varepsilon}{8192(k+1)}\right).
\]
Then \(k+l=O(\varepsilon^{-1}\log(1/\varepsilon))\),
\(\rho^{-1}=O(\varepsilon^{-2}\log(1/\varepsilon))\), and
\(\tau^{-1}=O(\varepsilon^{-1}\log(1/\varepsilon))\).
At the landmark approximation stage this yields
\[
\log(1/\delta_{\mathrm{approx}})
=O\!\left(\varepsilon^{-6}\log^7(1/\varepsilon)\right)
\quad\text{as }\varepsilon\downarrow0.
\]

The Linux receipt covers the link-cover theorem with the exact cubic choice. The same run compiled and audited its pivot-count dependency with one style warning. The warning was addressed at `f5c0db9`.


## Full removal modulus

Combining the checked link-cover theorem with the landmark and balanced-repair estimates gives the following mathematical bound. For \(0<\eta\le1\), use the preceding explicit parameters at \(\varepsilon=\eta/32\), and put \(\Lambda=\log(2/\varepsilon)\). The full removal argument then admits absolute-constant bounds
\[
\delta(\eta)\ge
\exp\!\left[-C\eta^{-7}\log^7(2/\eta)\right],
\qquad
N(\eta)\le
\exp\!\left[C\eta^{-7}\log^7(2/\eta)\right].
\]
For every integer \(n\ge N(\eta)\), a tetrahedron-free uniform three-graph with at most \(\delta(\eta)\binom n4\) one-edge four-sets consequently has a repair with at most \(\eta\binom n3\) edge changes, containing neither a tetrahedron nor a one-edge four-set.

### The number of labels

The current definitions give exactly
\[
K=\bigl((m+1)2^m\bigr)^{k+l}2^{kl}.
\]
Indeed, a row label consists of an optional center index and \(m\) Boolean entries. An anchor label contains \(k+l\) row labels and \(kl\) further Boolean entries.

Since \(m\ge1\), the elementary inequality \(m+1\le2^m\) gives
\[
\log K
=(k+l)\bigl[\log(m+1)+m\log2\bigr]+kl\log2
\le \bigl[2m(k+l)+kl\bigr]\log2.
\]
The explicit choices above satisfy
\[
k=O(\varepsilon^{-1}\Lambda),\quad l=O(\varepsilon^{-1}),\quad
\rho^{-1}=\Theta(\varepsilon^{-2}\Lambda),\quad
q=O(\varepsilon^{-2}\Lambda^2),\quad
m\le q^3=O(\varepsilon^{-6}\Lambda^6).
\]
Thus \(\log K=O(\varepsilon^{-7}\Lambda^7)\). The \(kl\) term contributes only \(O(\varepsilon^{-2}\Lambda)\).

### Explicit repair parameters

Choose
\[
A=\left\lfloor\frac{8(9K+3)}{\eta}\right\rfloor+1,\qquad
D=A+K+1,\qquad
\delta_{\mathrm{bal}}=\frac1{128D^4},
\]
and retain all three density restrictions
\[
\delta(\eta)=
\min\left(
\delta_{\mathrm{cover}},
\frac{\varepsilon}{8192(k+1)},
\delta_{\mathrm{bal}}
\right).
\]
They are positive and independent of the host size. The floor choice gives the strict inequality used by the balanced refinement,
\[
9K+3<\frac{\eta D}{8},\qquad K<D.
\]
Because \(K\ge1\) and \(0<\eta\le1\), it also gives
\[
\frac{72K}{\eta}<D\le\frac{99K}{\eta},
\qquad
\delta_{\mathrm{bal}}\ge\frac{\eta^4}{128\cdot99^4K^4}.
\]
The density cap from balanced repair therefore has
\[
\log(1/\delta_{\mathrm{bal}})
=\log128+4\log D
=O(\varepsilon^{-7}\Lambda^7).
\]
The cover cap has logarithm \(O(\varepsilon^{-6}\Lambda^7)\), and the scalar cap has logarithm \(O(\Lambda)\). Since the reciprocal logarithm of their minimum is the maximum of these three logarithms, the claimed lower bound on \(\delta(\eta)\) follows. Finally, \(\varepsilon=\eta/32\) and
\(\log(2/\varepsilon)=\log(2/\eta)+\log32\le6\log(2/\eta)\).

### Host-size threshold and rounding

An explicit threshold is
\[
N_{\mathrm{land}}
=\left\lfloor\max(1/\gamma,1/\rho)\right\rfloor+1,
\qquad
N(\eta)=\max(N_{\mathrm{land}},\,2D,\,6).
\]
For \(n\ge N_{\mathrm{land}}\), set \(r=\lceil\gamma n\rceil\) and \(d=\lceil\rho n\rceil\). Then
\[
0< n,\quad r,d\le n,\quad
\gamma\le r/n\le2\gamma,\quad d\le2\rho n.
\]
The four normalized landmark-error terms are bounded by
\(\varepsilon/32,\varepsilon/32,\varepsilon/32,\varepsilon/64\), with the reciprocal term strict. Their sum is less than \(7\varepsilon/64<\varepsilon/4\). The block-coupling coefficient satisfies
\[
(3k+l)\,2d
\le4(3k+l)\rho n
<\frac{\varepsilon n}{8}
<\frac{\varepsilon n}{2}.
\]
The cover argument applies to every positive \(n\). Its finite sampling condition is \(4\le m+q+1\), which follows from \(q\ge64\).

For \(n\ge2D\), the block size \(s=\lfloor n/D\rfloor\) obeys
\[
s>0,\quad Ks<n,\quad sD\le n\le2Ds.
\]
The balanced density cap gives \(b\le s^4/8\) for the number \(b\) of one-edge four-sets, hence the strict selection condition \(4b<s^4\). The existing repair theorem uses \(n\ge6\) for its unordered-triple normalization. These are exactly the lower-size requirements of the source-level endgame.

Here \(N_{\mathrm{land}}=O(\varepsilon^{-2}\Lambda)\), while \(D\le99K/\eta\). It follows that \(\log N(\eta)=O(\eta^{-7}\log^7(2/\eta))\), establishing the displayed bound on the threshold as well.

The displayed finite inequalities give the exponential estimates on paper. Lean checked the landmark decay, exact label cardinality and balanced denominator. The final estimates in exponential form await native verification. [Landmark decay](../W390LandmarkDecay.lean) · [Label cardinality](../W390LabelCardinality.lean) · [Balanced denominator](../W390BalancedParameters.lean) · [Windows module audit](../receipts/47623570610/quantitative-closure.json)

The landmark theorem specifies the sample lengths, both rounded radii, the link-cover density and the host threshold. Lean checked the revised landmark theorem at `64cee04`. Given a finite bounded-table estimate, the kernel-checked `removal_with_explicit_parameters` returns the density minimum and the maximum of the three size thresholds displayed above. [Landmark parameters](../W390SharpLandmarkParameters.lean) · [Repair parameters](../W390QuantitativeRemoval.lean) · [Quantitative module audit](../receipts/47623570610/quantitative-closure.json)

### Every finite host size

Suppose the eventual theorem supplies a density \(\delta_0>0\) and threshold \(N\). The same edit tolerance works at every order with
\[
\delta_{\mathrm{all}}=\min\!\left(\delta_0,\frac{1}{N^4+1}\right).
\]
For \(n<N\), the number of one-edge four-sets is at most \(\binom n4/(N^4+1)<1\). This integer is zero, so the input graph itself is a repair of cost zero. For \(n\ge N\), the original repair applies. In particular the exponential lower bound for the density retains the same order in \(\eta\), since \(\log(N^4+1)\le\log 2+4\log(\max(1,N))\). Lean checked `simultaneous_induced_removal_all_orders` for every positive real tolerance and every finite order. [Finite-order corollary](../W390AllOrders.lean) · [Quantitative module audit](../receipts/47596330639/quantitative-closure.json)

The quantitative variant combines the explicit table size, density, and threshold with the finite-order argument in `W390ExplicitRemoval.all_orders` for \(0<\eta\le1\). For arbitrary \(\eta>0\), `all_positive_tolerances` uses the density for \(\min(\eta,1)\) and retains the same repair. Its native job applies the parameterized `W390Bounded` patch to a temporary copy and audits the 50 reachable modules. The canonical submission uses the original 32-module assembly. A kernel receipt for the variant is pending. [Closed finite-order theorem](../quantitative/W390ExplicitRemoval.lean) · [Table parameters](../quantitative/W390ExplicitApproximation.lean)
