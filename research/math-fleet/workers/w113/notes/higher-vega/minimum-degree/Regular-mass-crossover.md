# Regular sparse mass near one half when the triangle density is small

Let \(T\) be the unordered triangle mass in a finite weighted \(d\)-regular graph of total mass one. The minimum unordered edge mass among selectors of mass \(q\) is \(\beta_q\). Let \(L(q)=(5q-2)/25\), \(K_0=15/8\), \(b_0=125T/4\), and use the mean degree shortfall hypothesis \(D=(1/3-d)_+\le\kappa_0/2\) of the [regular half theorem](Regular-second-order-triangles.md). Allow the mass and the common degree to vary together:
\[
               q=\tfrac12+\xi b_0,\qquad d=\tfrac25+\lambda b_0^2 .
\]
For \(T>0\) tending to zero, uniformly on compact subsets of \((\lambda,\xi)\)-space,
\[
               \beta_q\le L(q)+K_0T+b_0^2 H(\lambda,\xi)+O(T^3).
\]
Every coefficient is attained by an exactly regular finite simple graph sequence with the measured degree parameter tending to \(\lambda\). For \(\lambda=0\), the finite degrees can be exactly \(2n/5\). The mass may be specified using the actual \(T\) of each realized graph. Integer-size selectors obey the same sharp asymptotics when their rounding error is negligible at the stated scale.

Write \(\nu=2|\xi|/5\) and
\[
 s_*=\min\{1,\max\{\,2/5-\lambda,\ 4/5+2\sqrt{10}\,\nu\,\}\},\qquad
 a_* = s_*/2-2/5 .
\]
For \(a\ge0\) put \(D_\nu(a)=-\nu/2\) if \(a\le\nu\), and \(D_\nu(a)=-a/4-\nu^2/(4a)\) if \(a>\nu\). The formula is
\[
 H(\lambda,\xi)=-2/25+3s_*/20+D_\nu(a_*)
             -\tfrac3{80}(\lambda+s_*-2/5)_+
             -\tfrac1{20}(2/5-\lambda-s_*)_+ .                    \tag{1}
\]
At equality through second order, the ordered density within the exceptional part converges to \(s_*\) for every fixed pair of parameters. The displayed formula is even in \(\xi\). Indeed the exact complement identity on a regular graph is
\(\beta_{1/2+x}-\beta_{1/2-x}=d x\), while
\(L(1/2+x)-L(1/2-x)=2x/5\). Thus complementary masses can first differ in their excesses at order \(T^3\) in this regime.

Two specializations give the distinct transition scales. Allowing the common degree to vary freely, the largest coefficient is
\[
 H_{\rm free}(\xi)=
   \begin{cases}9/200-2\xi^2/5,&|\xi|\le1/4,\\
                 7/100-|\xi|/5,&|\xi|\ge1/4.
   \end{cases}
\]
Here \(s_*=1,\lambda=-3/5\). At exact common degree \(2/5\) it is
\[
 H(0,\xi)=
   \begin{cases}
    1/40-\sqrt{10}\,|\xi|/50, &0\le|\xi|\le1/(4\sqrt{10}),\\
    9/400-2\xi^2/5,           &1/(4\sqrt{10})\le|\xi|\le1/4,\\
    19/400-|\xi|/5,           &|\xi|\ge1/4.
   \end{cases}
\]
The critical values in these formulas concern changes of mass of order \(T\) around a half. They recover the sharp fixed-half coefficients \(5625/128\) and \(3125/128\), respectively, after multiplication by \((125/4)^2\).

## The physical upper bound

It suffices to consider a sequence with \(\beta_q\ge L(q)+K_0T-C T^2\), taking \(C\) large on the compact parameter range. Since \(K(q)=25q^2(4/5-q)=K_0+O(T)\), every estimate (1)–(4) of the [unrestricted second-order theorem](Sharp-second-order-triangles.md) applies. Its exceptional set has mass \(b=125q^2T+O(T^2)=b_0+O(T^2)\). Write \(a=1-b\), \(s=2E_B/b^2\), \(\bar p=Z/(ab)\) for the physical cross density. The five remaining class masses are \(a/5+O(T^2)\). All unmarked defects and unmarked triangles have mass \(O(T^2)\). The total marked deviation from the constant neighbor profile is \(O(T^2)\), including the cut estimate for \(B\times U\).

The regular degree identities of the [half proof](Regular-second-order-triangles.md) continue to give \(d=2/5+O(T^2)\), even if no detuning has been prescribed, and
\[
 \bar p=\tfrac25+(\tfrac25-s)b+O(T^2),\qquad
 F_U-M_U=\tfrac12(\lambda+s-\tfrac25)b_0^2+O(T^3).
\]
For the first unrestricted-degree conclusion one may use \(p_0(q)=2/5+O(T)\) instead of \(2/5\) in the neighbor estimate since its total cost is only \(bO(T)=O(T^2)\). All ten unmarked occupancy coefficients and their pair probabilities vary by \(O(T)\) when \(q\) changes by \(O(T)\). The net charge (2) of the half proof therefore changes by \(O(T^3)\), uniformly over marked occupancy \(x\in[0,1]\).

Take the ten genuine selectors of unmarked mass \(q-xb\), initially assigning the fraction \(x\) to every marked vertex. Apply the adaptive correction \(\theta(v)\) from the unrestricted proof for the **actual** \(q\), with \(p_0=1/(5q)\) and nominal \(r=2(4/5-q)\). For every marked vertex, the sum of its five unmarked neighbor deviations is \(d-\mu(N(v)\cap B)-p_0=O(T)\). Thus replacing \(J_r\) by \(J_x\) changes the integrated correction by \(O(T)\int_B\theta=O(T^3)\), uniformly even when \(x\) is 0 or 1. This pays the negative part of \(K(q)\int_B E(\delta)\). Replacing \(K(q)\) by \(K_0\) in this variance term costs \(O(T^3)\), since \(|\int_B E(\delta)|=O(T^2)\). The nonnegative triangles with three marked vertices can be dropped.

The physical mean template, cross and inner selector costs, before the variance adjustment, are
\[
  \tfrac{a(q-xb)}5-\tfrac{2a^2}{25},
   \qquad x(q-xb)b\bar p,\qquad \tfrac12 s x^2 b^2
\]
up to \(O(T^3)\) in the upper inequality. The corresponding triangle contributions, apart from the paid variance and the unmarked term, are \(ba^2\bar p^2/5 +p_0^2 a s b^2/2+O(T^3)\). All formulas can therefore be expanded directly with coefficient \(K_0\) on triangles. At mass \(1/2\) the coefficient per \(b^2\) is the regular half expression. The change due to \(q-1/2\), after subtracting the exact \(L(q)\), is
\[
   -b(q-1/2)/5+x b\bar p(q-1/2)
       = (2/5)\xi(x-1/2)b_0^2+O(T^3).
\]
The old variance expansion and the net charge were already uniform to cubic error. Consequently for every \(x\in[0,1]\) the sharp upper candidate per \(b_0^2\) is
\[
 -\tfrac2{25}+\tfrac3{20}s+(2/5-s/2)(x-x^2)
    +\tfrac{2\xi}{5}(x-1/2)
    -\tfrac3{80}(\lambda+s-2/5)_+
    -\tfrac1{20}(2/5-\lambda-s)_+ .                             \tag{2}
\]

For \(s\le4/5\), the dependence on \(x\) is concave, so an endpoint has minimum \(-\nu/2\) for the two \(x\)-terms together. For \(s>4/5\) let \(a'=s/2-2/5\). Completing the square gives the minimum \(D_\nu(a')\), attained at the endpoint selected by the sign of \(\xi\) if \(\nu\ge a'\), or at \(x=1/2-(2\xi/5)/(2a')\) if \(\nu<a'\). The minimum in (2) before \(s=4/5\) increases strictly in \(s\) on both sides of the charge switch. Above \(4/5\), in the endpoint regime, its derivative in \(s\) is also strictly positive. In the interior regime and positive-net region its derivative in \(a'\) is \(-1/40+\nu^2/(4a'^2)\), and before the net charge switches the derivative is strictly positive. Maximizing gives exactly \(s_*\) and (1), including all ties at transitions. The maximum in \(s\) is unique. Removing the net penalty by setting \(\lambda=2/5-s\) leaves a strictly increasing function of \(s\); this gives the free formula. Inserting \(\lambda=0\) gives the three stated pieces.

## Exact finite attainment and replay

Use the six-block regular construction of the half proof with exceptional mass \(t\to0\), rational \(s_t=s_*+O(t)\), \(0<s_t<1\), and \(d_t=2/5+(\lambda+O(t))t^2\). Write \(p_t=(d_t-s_t t)/(1-t)\). The signed change on the unmarked pairs is realized by the same two alternatives \(y_t\ge0\) and \(y_t<0\). Compute its actual unordered triangle mass, then use the selector mass \(q_t=1/2+\xi(125/4)T_t\). The restriction \(q_t=1/2+O(t)\) keeps the same ten unmarked base minimizers for all \(h=xt\in[0,t]\). The other finitely many base endpoints retain their old strict gap. The total cross and exceptional edge costs remain \(p_t h(q_t-h)+s_th^2/2\). Thus the exact expansion is (2) uniformly in \(x\). The minimizing \(x\) is obtained from the endpoints and the actual stationary point of this quadratic, when feasible. Optimization commutes with the uniform cubic error. The measured \(\lambda\) differs from the target by \(O(t)\); (1) is Lipschitz as a supremum and infimum of the uniformly Lipschitz costs (2). This also permits rational approximation of the required density at a radical maximizer.

Choose the order of the cyclic biregular realizations large enough to make all physical cut, mass rounding and triangle errors \(o(t^3)\), as in the regular half proof. Replacing the model \(T_t\) in the desired mass by the sample's actual \(T\) changes \(q\) by \(o(t^3)\). For a nonnegative graph of total mass one, a perturbation of a feasible selector's total mass by \(\eta\) changes the optimal cost by at most \(|\eta|\): trim or fill the required mass and use the uniform marginal degree bound one. This verifies the stated normalization on the actual regular finite graphs. The same approximations and bounds apply to regular graphons with their actual degree and triangle mass.

[Exact rational and ordered quadratic-field verifier](endpoint/verify_regular_mass_crossover.mjs) · [Replay and physical model measurements](endpoint/regular-mass-crossover-replay.json).
