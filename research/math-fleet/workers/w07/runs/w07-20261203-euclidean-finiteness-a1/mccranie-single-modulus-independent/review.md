# Independent audit of the single-modulus test in the middle order

**Verdict on the corrected manuscript. Approved within the stated scope.** The congruence is equivalent to the original equation for the filtered candidates specified in the manuscript. The strict residual bound and uniqueness of a possible small positive root both hold. The Vieta and continued-fraction observations hold for hypothetical solutions in this order. The corrected norm paragraph gives the general residual identity and explicitly assumes $H=0$ before drawing its norm and continued-fraction consequences. The two-sided defect filter alone does not imply that equality. The audit finds no exclusion of all remaining candidates. [Reviewed manuscript](../mccranie-residual-review-20261203/middle-single-modulus.md)

| Input | SHA-256 of reviewed bytes |
| --- | --- |
| `middle-single-modulus.md`, corrected and approved | `23e455ee30413c9bef4733c8508e4f7d0f0eb4e3d1ab83c63428730ce777bd29` |
| Initial manuscript reviewed before the norm-scope correction | `f4dce59868d941d6543a174e288d1c6d2d9a330c688ad647b28ce92a976aed83` |
| `middle-four-two-remainder.md` | `5cdcdae0c1dd3ff59e72502ab0a4b93e1714c365fd1c4c35f2cb1914d56f4c62` |
| `middle-order-delta.md` | `ec2984bca2f41e80aeab5e1f36202cccd75b23274d6cee289100380619f55ef4` |
| `near-diagonal-exclusion.md` | `b490f8ac973b0a5f9e7cf56a7630d224f4931a50cc1e17106794494ab0518663` |
| `middle-order-largest-prime-gap.md` | `ae91c52d85b1aa136d05f56f7173f231ea2f7202fbd2a1b717119b7097cb7dc6` |

I checked the corrected source against the initial digest. Replacing only the new introduction to the norm paragraph with its earlier wording recovers the original file byte for byte. The congruence, interval, Vieta and numerical estimates are unchanged.

## From a residue to an equality

Write $U=r^2+r+1$, $M=p^4r^2$ and $S=1+q+\cdots+q^9$. The residual is $H=kFSU-Nq^9M-(k-1)$, and $K=kFU+(k-1)(q-1)$. Multiplying $H$ by $q-1$ and using $(q-1)S=q^{10}-1$ gives $(q-1)H=gq^9-K$ identically. Thus $q^9\mid K$ is equivalent to $q^9\mid H$, since $q$ and $q-1$ are coprime.

Both endpoints of the interval matter. We have $K>kM$ because $F>p^4$ and $U>r^2$. At the upper end,

$$NM-K=(Np^4-kF)r^2-kF(r+1)-(k-1)(q-1).$$

The identity $Np^4-kF=(p-N)(p^3+p^2+p+1)+1$ makes this coefficient larger than $p^3$. Also $kF<(p-1)F=p^5-1<p^5$. Since $q\ge p+2$ and $r>q^2$, we have $r-p^2\ge2$ and $r^2-p^2(r+1)=(r-p^2)r-p^2>r$. Already $r>q^2>(k-1)(q-1)$. These strict inequalities give $K<NM$.

The explicit filter puts $gq^9$ in the same open interval $(kM,NM)$, whose length is $M$. Hence $|H|<M/(q-1)$. Positivity of $d$ gives $r<N(p-1)(q-1)/\ell<p^2(q-1)/\ell$. It follows that $M/(q-1)<p^8(q-1)/\ell^2<q^9$. An integer divisible by $q^9$ in this strict range must vanish. Conversely $H=0$ implies the congruence directly. Necessity of the filter for true solutions also follows from the proven bounds on $K$ and the identity $gq^9=K$ when $H=0$. [Double-quotient reduction](https://github.com/tharunekam/math-work/blob/0b88f52e5d78e67a6ea6da6d924619e905252e60/research/math-fleet/workers/w07/runs/w07-20261203-math-notes-4142c93325fb-a1/research-resume/mccranie-euler-exponent/middle-four-two-remainder.md)

If $q\mid F$, then $K\equiv-(k-1)\not\equiv0\pmod q$. Otherwise $kF$ is invertible modulo $q^9$, and completing the square gives the displayed residue for $(2r+1)^2$. For two distinct positive roots the congruence forces $q^9\mid(r_1-r_2)(r_1+r_2+1)$. Each root is below $p^2q/\ell<q^3$, so this nonzero product has absolute value below $q^3(2q^3+1)<q^9$. This proves uniqueness in the given interval even if the quadratic has a repeated root modulo $q$. The argument does not establish existence.

## The three Vieta partners

For a hypothetical solution, the quadratic in $r$ is $Gr^2+(G-g)r+G-Q=0$. Since $G-Q=-Lr$ with $L,G>0$, the other root is $-L/G<0$. In the last elimination identity the polynomial in $\ell$ has leading coefficient $G$ and constant term $Gd(d-A(p-1))=-Gd\ell r$. Dividing the root product by the positive known root gives $-dr$. As a polynomial in $d$ the same identity has leading coefficient $G$ and constant term $\ell(G\ell+AB)=\ell dL$. The partner in $d$ is therefore $\ell L/G=\ell(r+1-g/G)$.

The bound $g/r<2/(\ell q)$ gives $\ell L/G>\ell(r+1)-2r/(qG)>r(1-2/q)$. In the other direction $d/r=B/p^4+E/r$, with $0<E<1/(3p)$. The established $27q^8<p^{10}$ implies $q<p^{5/4}<p^2$. Since $k<p$, we obtain $d/r<1/p+1/(3pr)<4/(3p)\le4/15<1/3$. With $q\ge13$, the proposed partner strictly exceeds $d$. These calculations test replacement of one displayed coordinate while the coefficients of its quadratic are held fixed. They do not preclude a descent involving several simultaneous changes. [Elimination identities and exponent bound](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/middle-order-delta.md) · [Bound on the remainder $E$](https://github.com/tharunekam/math-work/blob/6fa2c2fba5cef9b5629b095751eac376e5019157/research/math-fleet/workers/w07/runs/w07-20261203-mccranie-remainders-a1/mccranie-residual-review-20261203/middle-order-largest-prime-gap.md)

## The norm and the continued fraction

On any candidate, $gS-NM-(k-1)q=qH$. Consequently, with $T=g+(k-1)q(q-1)$, there is the exact residual identity

$$gq^{10}-AM-T=q(q-1)H.$$

In particular the manuscript’s norm equation holds on the solutions under discussion. The defect filter and $r<p^2q/\ell$ give $0<g<p^9/q^7<p^2$. Thus $0<T<2q^3<q^5$. If $g/A=(a/b)^2$ for coprime positive integers $a,b$, coprimality in $gb^2=Aa^2$ yields $g=ca^2$ and $A=cb^2$ with $c$ a positive integer. For $H=0$ the norm equals $c(aq^5-bp^2r)(aq^5+bp^2r)$. The first factor in parentheses is a positive integer because $T>0$, and the second exceeds $q^5$. Their product is too large. This proves irrationality under the stated solution assumption.

For $x=\sqrt{g/A}$ and $y=p^2r/q^5$, the norm gives $x>y$ and $q^{10}(x-y)=T/(A(x+y))$. The denominator is smaller than $2\sqrt{Ag}<2q\sqrt A$, and $T>(k-1)q(q-1)$. Thus $q^{10}(x-y)>(k-1)\sqrt{q-1}/(2\sqrt{k+1})>1$ because $(k-1)^2\ge k+1$ and $q\ge13$. The fraction $y$ is in lowest terms since $q$ divides neither $p$ nor $r$. Its error exceeds $1/(q^5)^2$, ruling out this particular regular continued-fraction convergent. The nonsquare norm can still be compatible with an integer solution, and other approximants have not been excluded.
