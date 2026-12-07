# The exact sparse-half response to a mean degree deficit

Let \(T>0\) be the unordered triangle mass in a finite weighted graph of total mass one, \(\beta\) its minimum fractional half-edge mass, and \(d(v)\) its physical normalized degrees. Put
\[
 b_0=125T/4,\qquad d_*=2/5+\lambda b_0^2,\qquad
 D_\lambda=\int(d_*-d(v))_+\,d\mu(v).
\]
For fixed \(\lambda\in\mathbb R\) and \(e\ge0\), the sharp upper envelope under \(D_\lambda\le e b_0^2\) is
\[
               \beta \le 1/50+(15/8)T+b_0^2 H(\lambda,e)+O(T^3)
              \qquad(T\downarrow0).
\]
The upper error is uniform on every compact subset of parameter space. For each pair of parameters there are even-order finite simple graph sequences attaining the coefficient, also for ordinary halves. Their vertices occupy one or two physical degree classes.

Write \(L=\lambda-e\). The formula has three regimes:
\[
 H(\lambda,e)=
 \begin{cases}
  1/40-3L/80, & L\ge-2/5,\\[2pt]
  3/100-L/40, &-3/5\le L\le-2/5,\\[2pt]
  9/200+t/20-5t^2/8,\quad
       t=\min\{1/25,\ e,\ (e-\lambda-3/5)/2\}, & L\le-3/5.
 \end{cases}                                                         \tag{1}
\]
The unrestricted coefficient \(2875/64\) per \(T^2\) becomes attainable precisely when \(e\ge1/25+(\lambda+16/25)_+\). At the physical degree floor \(2/5\), i.e. \(\lambda=0\), the four pieces as the allowed deficit increases are
\[
 H(0,e)=
 \begin{cases}
  1/40+3e/80, &0\le e\le2/5,\\
  3/100+e/40, &2/5\le e\le3/5,\\
  23/500-(5/32)(17/25-e)^2, &3/5\le e\le17/25,\\
  23/500, &e\ge17/25.
 \end{cases}
\]
In particular there is a strict deficit cost even though the first-order slope \(15/8\) never changes. The first two regimes can be attained with an exactly regular graph. In the third regime there is an explicit clique of exceptional mass \(b_0+O(T^2)\).

## Upper bounds using original degree integrals

Use the genuine physical partition and notation in the [one-sided degree theorem](Minimum-degree-second-order.md). On competitive sequences \(b=\mu(B)=b_0+O(T^2)\) is the exceptional mass, \(s\in[0,1]\) its internal ordered edge density, \(k=(\bar p-2/5)/b\) its mean cross-density slope, and \(z=(F-M)/b^2\) the signed unmarked edit. Write \(l_B=b^{-2}\int_B(d-2/5)=k+s-2/5+O(T)\) and \(l_U=b^{-2}\int_U(d-2/5)=k+2z+O(T)\). Its established estimates hold since \(D_\lambda=O(T^2)\).

For any prices \(P,U\ge0\), \(U\le3/80\), \(P+U\le1/20\), choose an exceptional occupancy law with mean \(c=3/5-2(P+U)\) and second moment \(n\). The verified tilted neighbor inequality holds for this entire interval \(1/2\le c\le3/5\). With unmarked charge price \(\eta=2U\), the physical cost bound (5) in the degree theorem is
\[
 \frac{\beta-1/50-(15/8)T}{b^2}
 \le \frac1{25}+\frac c5-\frac{2n}5-\frac{2P}5
      +\left(\frac n2-\frac3{20}+P\right)s -P l_B-U l_U+O(T).
\]
The degree budget pays \( -P l_B-U l_U\le-\lambda U+e\max(P,U)+O(T)\). Taking \(n=\max\{c^2,3/10-2P\}\), which always lies between \(c^2\) and \(c\), gives the general upper certificate
\[
 H_{\rm upper}\le
   \frac1{25}-(\lambda+2/5)U+
   \frac1{10}\big[(3/5-2P-2U)^2-3/10+2P\big]_+ + e\max(P,U).   \tag{2}
\]
Such a law is realized by mixing the deterministic value \(c\) with a Bernoulli random variable of that same mean. Formula (2) uses \(s\le1\) and costs at most \(O(T^3)\) in physical normalization. In particular there is no assumption of maximum degree or pointwise regularity.

For \(L\ge-2/5\) use \(P=0,\ U=3/80\). For \(-3/5\le L\le-2/5\) use \(P=U=1/40\). These give the first two expressions of (1). In the third regime put \(t\) as in (1), \(c=1/2+5t/2\), \(h=1/20-5t/4\). If \(\lambda+3/5+t\le0\) use \(P=h,\ U=0\). Otherwise use \(P=U=h/2\). When \(t=1/25\) both give zero prices. All prices are feasible. The bracket in (2) is nonnegative: for \(P=h\) it is \(1/20+25t^2/4\), and for \(P=h/2\) it is \(5t/4+25t^2/4\). Thus the deterministic choice \(X=c\) has the needed second moment. If \(t<1/25\), the total active budget equals \(t+(\lambda+3/5+t)_+=e\). Substitution, also at saturation where both prices vanish, gives \(9/200+t/20-5t^2/8\). This strictly increases through \(0\le t<1/25\) and equals \(23/500\) at \(1/25\). The budget necessary for saturation follows directly from both nonconstant arguments of the minimum defining \(t\).

## Attainment and the two physical degree classes

In the first two regimes choose the [original exactly regular models](Regular-second-order-triangles.md) with measured detuning \(L+O(T)\), using their fully checked upper-cost half and count of all triangles. Their normalized shortfall equals \(e b_0^2+O(T^3)\), since their common degree is \(2/5+L b_0^2+O(T^3)\). One can increase the input detuning by \(C b_0\) to stay inside the exact budget, with only cubic cost. For \(e=0\) this is exactly the [one-sided construction](Minimum-degree-second-order.md).

In the third regime give a clique an exceptional mass \(b\), place the remaining mass on five equal complete-cycle base classes, and put cross density
\[
                            p=2/5-(3/5+t)b .
\]
The internal base has no edits. The normalized degree of each base vertex is \(2/5-(3/5+t)b^2\). Each exceptional vertex has degree \(2/5-t b+(3/5+t)b^2\). The one-vertex part of the triangle count is \(b(1-b)^2p^2/5\); the other two parts are \((1-b)b^2p^2/2\) and \(b^3/6\). Hence \(b_0=b+O(b^2)\). To order \(b^2\), the actual deficit contributions of the exceptional and base vertices, divided by \(b^2\), are \(t\) and \((\lambda+3/5+t)_+\), respectively. This is precisely the paid budget when it is binding.

For captured exceptional fraction \(x\) the original energy is the balanced-cycle minimum for the residual mass plus \(p x b(1/2-xb)+x^2b^2/2\). Its stationary minimizer is \(1/2+5t/2+O(b)\), uniformly separated from 0 and 1. Equivalently the second-order unmarked/marked expansion at \(s=1,\ k=-(3/5+t),z=0\) is the physical quadratic (5) of the degree theorem with \(n=x^2\). Its minimum is exactly (1); the \(O(b^3)\) expansion is uniform for \(0\le x\le1\). The ten cycle selectors attain the base minimum simultaneously for every \(x\).

To impose the exact budget in finite approximants, use rational parameters approaching the prescribed ones and increase \(p\) by \(C b^2\). This changes the optimized coefficient by \(O(b)\). It raises the base degree by \(C b^3\) and exceptional degree by \(C(1-b)b^2\); the resulting change to \(b_0\) is only \(O(b^3)\). For a binding positive budget, at least one of the two positive deficit coefficients is nonzero, so a sufficiently large fixed \(C\) absorbs the \(O(b^3)\) budget error. With zero budget, the exceptional degree at \(t=0\) can be raised this way to the specified floor and the base degree has either slack or the same \(O(b^3)\) boundary error. Equivalently use the already verified one-sided regular lower example in this last zero-budget case. For an already slack budget a correction is unnecessary. Use the [biregular circulant implementation](Regular-second-order-triangles.md) for the cross pairs, and a genuine clique for the exceptional block. The discrepancy of finite clique degrees is at most \(1/n\), and all vertices in each of the two blocks have the prescribed common degree up to this error. Take even orders large enough to absorb the rounding in the two budget margins and obtain cut, triangle and cost errors \(o(b^3)\). This yields the stated examples under the actual mean deficit of the finite graph.

## Structural consequences inside the curved regime

For fixed parameters in the third regime with \(0<t<1/25\), any sequence attaining (1) up to \(o(T^2)\) must have \(s\to1\), \(F+M=o(b^2)\), and \(k\to-3/5-t\). In fact, in (2) the multiplier of \(s\) is strictly positive for either price choice, so losslessness forces \(s\to1\). The original physical wedge charge is at most \(-3F/40-M/16+O(T^3)\), whereas we retained only \(-2U(F-M)\) with \(2U\le1/20<3/40\). Thus both error masses are \(o(b^2)\). Along any subsequence with \(k\) convergent, the deterministic occupancy \(x=c=1/2+5t/2\) has an upper expression (5) equal to the limiting optimum, since all the intermediate upper bounds are then equal. Every nearby deterministic \(x\in[1/2,3/5]\) is also a valid tilted upper. The interior point \(c\) must therefore be stationary for the limiting quadratic in \(x\); its derivative equation is \(1/5+k/2+(1/5)c=0\). This forces \(k=-3/5-t\) on every subsequence. The total degree identities consequently recover the two signed block mean-degree shifts \(-t b+o(b)\) on \(B\) and \(-(3/5+t)b^2+o(b^2)\) on its complement. These are conclusions about original physical edges and degrees, even when individual vertices have different degrees from their block means.

[Exact primal and dual checks and finite models](endpoint/verify_degree_deficit_profile.mjs) · [Rational replay](endpoint/degree-deficit-profile-replay.json).
