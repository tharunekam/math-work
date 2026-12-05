# Two more empty sites in a Bose ruler

Let \(q\geq 5\) be a prime power, \(F=\mathbb F_q\), \(E=\mathbb F_{q^2}\), \(M=q^2-1\), and \(h(N)\) the largest size of an integer Sidon set in \([1,N]\). For every prime power \(q\geq2^{236}\), **there is a primitive generator whose Bose ruler has \(2q\) consecutive empty sites**, so
\[
 h\big((q-1)^2-2\big)\ \geq\ q .
\]
This is an ordinary mathematical proof using the previous exceptional-cubic calculation and published character-sum theorems. It addresses one set of interval lengths in Erdős 30. It gives bounded surplus over the square root.

## A forced phase with two marked neighbors

Write \(x\) for a primitive element, \(y=x^q\), \(t=x+y\), \(n=xy\). Use the ruler of exponents with trace one. If
\[
 C(t,n)=t^3-5nt+n+n^2\ne0,
\]
the finite-field mean in [the preceding calculation](bose-exceptional-curve.md) gives a nonzero phase \(z\) with \(\operatorname{Tr}(x^iz)\ne1\) for \(0\leq i<2q-1\). If the ruler has no run of \(2q\) empty sites then both neighboring sites of this run are marked. On putting \(h=z/x\), their equations become \(\operatorname{Tr}(h)=\operatorname{Tr}(y^2h)=1\), because \(x^{2q}=y^2\). Solving gives
\[
 z=z_0=\frac{x(1-x^2)}{y^2-x^2}.
\]
Indeed \(y/x\) has order \(q+1>2\), so the denominator is nonzero. Consequently any condition forcing an interior trace to one at this particular phase proves a run of \(2q\) sites for this generator.

## Odd characteristic

Take the conic \(x^2+y^2=2\). Direct substitution gives \(\operatorname{Tr}(xz_0)=x^2+y^2-1=1\). This is an interior site. On the conic \(n=(t^2-2)/2\), hence
\[
 4C=t(t^3-6t^2-2t+20).
\]
There are at most four exceptional trace values and two points for each trace. This estimate includes characteristic three and five since the leading coefficient stays one.

Choose \(\beta\in E^\times\) with \(\beta^q=-\beta\) and put \(b=\beta^2\in F^\times\). The parametrization \(u=(1-bs^2)/(1+bs^2), v=2s/(1+bs^2)\) satisfies \(u^2+bv^2=1\). Let
\[
 f(s)=u+\beta v=\frac{1+2\beta s-bs^2}{1+bs^2}.
\]
For \(s\in F\) where this is defined, \(x=f(s)\) has conjugate \(y=u-\beta v\). The finite parameter is recovered from \(s=v/(1+u)\), so the parametrization is injective on this set. A root of its numerator is simple (discriminant \(8b\ne0\)), is not a pole, and is not a root of its coefficient conjugate \(\sigma f\). Indeed a common zero of the two numerators must have \(4\beta s=0\), impossible. At a pole, a vanishing numerator would give \(\beta s=-1\) while \(bs^2=-1\), impossible in odd characteristic.

For a nontrivial multiplicative character \(\chi\) on \(E^\times\), the function \(f(s)f(s^q)=f(s)(\sigma f(s))^q\) therefore has a simple zero, so cannot be an \(\operatorname{ord}\chi\)-th power. Fu and Wan, Theorem 4.5 (version 3), applies with extension degree 2 and sum of degrees of the distinct finite factors at most 4. It gives \(\left|\sum_s\chi(f(s))\right|\leq 7\sqrt q\), with zeros and poles omitted. At least \(q-4\) finite parameters remain. The point at infinity was never included in this count. [Fu and Wan](https://arxiv.org/pdf/1303.3650)

## Even characteristic

Use the interior index 5, valid for \(q\ge5\). Since \(\operatorname{Tr}(x^3)=t^3+nt\),
\[
 \operatorname{Tr}(x^5z_0)
 =\frac{\operatorname{Tr}(x^6)+\operatorname{Tr}(x^8)}{t^2}
 =\left(\frac{t^3+nt+t^4}{t}\right)^2 .
\]
Thus \(n=t^3+t^2+1\) forces this trace to one. On this curve \(C\) is monic of degree six in \(t\), so at most twelve points need to be removed.

Choose \(\beta\) of relative trace one, put \(\delta=\beta^2+\beta\in F\), and take the smooth projective model \(D\) of
\[
 w^2+w=t+1/t+1+\delta.
\]
The two simple poles of the right side preclude the form \(g^2+g\) over the algebraic closure, so the cover is geometrically connected. The Artin–Schreier genus formula (equivalently Riemann–Hurwitz, with different exponent 2 at both simple poles) gives genus one. Each of \(t=0,\infty\) has a unique point above it. Set \(f=t(w+\beta)+1\); with \(\sigma\) the coefficient conjugation, \(\sigma f=f+t\). The equation gives the function identity \(f\,\sigma f=t^3+t^2+1\). Every \(F\)-point with finite nonzero \(t\) gives a genuine field element \(x=f\) having the stated trace and norm. From \(x\) one recovers \(t=\operatorname{Tr}(x)\) and \(w=(x+1)/t+\beta\); thus these points give distinct \(x\).

The three nonzero geometric roots of \(t^3+t^2+1\) are simple. The cover is étale at each, and \(f,\sigma f\) cannot vanish together there since their difference is \(t\). Hence \(f\) has a simple zero distinct from all conjugate zeros and poles. Indeed over each of the three roots the involution \(w\mapsto w+1\) interchanges \(f,\sigma f\), giving three zeros of each. The only pole of either is over infinity (there \(t,w\) have pole orders 2 and 1). At the point above zero \(t\) has order 2 and \(w\) pole order 1, so \(f=1\) there.

Delete the six zeros, the shared pole at infinity, and the point at zero. This is a Frobenius-stable set of eight geometric points. Hasse–Weil leaves at least \(q+1-2\sqrt q-8\) rational points. For a nontrivial \(\chi\) of \(E^\times\) the Kummer sheaf of \(f\) is tame, pure of weight zero and rank one, as is its tensor induction to \(F\). Over the quadratic extension the latter is the Kummer sheaf for \(f(\sigma f)^q\) with character \(\chi\) (Fu and Wan, Proposition 2.1 and the geometric Frobenius conjugation formula in their Remark 2.2, or the identical Kummer computation in the proof of Theorem 4.5). The simple zero of \(f\) described above has valuation one in this product, giving nontrivial geometric monodromy. Applying Theorem 4.2 to this open genus-one curve gives
\[
 \left|\sum_{P}\chi(f(P))\right|\le(2\cdot1-2+8)\sqrt q=8\sqrt q .
\]
Both the pole at infinity and the separately excluded point over zero are included in the constant. [Fu and Wan, §§2,4](https://arxiv.org/pdf/1303.3650)

## Sieve and explicit range

Put \(W=2^{\omega(M)}\), \(\theta=\varphi(M)/M\). For \(a\in E^\times\) the primitive indicator is
\[
 {\bf 1}_{\rm prim}(a)=\theta\sum_{d\mid M}\frac{\mu(d)}{\varphi(d)}
              \sum_{\operatorname{ord}\chi=d}\chi(a).
\]
This is ordinary inclusion–exclusion for the cyclic group. The preceding estimates in either characteristic give at least
\[
 \theta\,\{q-2\sqrt q-7-8(W-1)\sqrt q\}
\]
primitive parameters. Since there are 54 primes below 256, and \(2\le p^{1/8}\) for \(p\ge256\), one has \(W\le 2^{54}M^{1/8}\le2^{54}q^{1/4}\). Also \(\theta\ge1/W\). At \(q\ge2^{236}\) this gives \(W\le\sqrt q/32\). The expression in braces exceeds \(q/2\) and the number of primitives exceeds 12. Thus in both characteristics a primitive generator remains after all cubic exceptions are discarded. The forced interior hit proves a \(2q\)-site empty arc. The complement has \(M-2q=(q-1)^2-2\) sites and contains all \(q\) marks; rotating it into an integer interval preserves the Sidon property.

## Exact finite checks

The accompanying verifier enumerates every primitive element at 17 odd primes and four binary powers. It checks the forced phase, both marked endpoints, the interior obstruction and the full cyclic trace-one period for every off-cubic point on the specified curves. There are 8,120 generators, 198 primitive points on the curves and 188 off-cubic certified gaps. The sufficient curves have no primitive points in some small fields, including \(q=8,13\); the asymptotic argument makes no claim that they supply an example at every smaller field.
