# Exact factorial survival moments and a third-order obstruction on actual square weights

Use the independent unit-rate exponential death queue, and let \(X_i\) be the integrated population during stage \(i\). In the \(m=k=n\) square the matching cost is \(\sum_{i=1}^m X_i/i\) in distribution. The all-dimensions covariance decomposition in all-dimensions-second-trace-sos.md gives \(\operatorname{Cov}(X_i,X_j)\le0\) for every \(i\ne j\). Tilting an earlier stage does not always decrease the variance of the later matching cost. For
$$
 W_m=\sum_{i=3}^m X_i/i ,
$$
the actual square at \(m=12\) has
$$
 \boxed{\displaystyle \kappa(X_2,W_{12},W_{12})
 =\frac{7029811909}{16869602889216000}>0.}
$$
The same positivity holds for all sufficiently large \(m\). It excludes a local third-order sign principle even on the genuine positive matching weights. It does not determine the sign of the full order-three numerator trace.

## All factorial moments of the stage-entry population

At a stage of rate \(s=m-i\), let \(Q\) count the survivors including the fresh birth. For \(p\ge1\),
$$
 E[(Q)_{\underline p}]
 =p!(s+1)^{\overline p}
    \sum_{s+p\le z_p\le\cdots\le z_1\le m}
        \frac1{z_1\cdots z_p}.
 \tag{1}
$$
If \(p>i\), the sum is empty. Indeed for a fixed chain of birth stages \(a_1>\cdots>a_p\ge s\) all those particles survive to \(s\) with probability \((s+1)^{\overline p}/\prod_{\ell=1}^p(a_\ell+\ell)\). On each intervening horizon of rate \(t\), integrate the probability \(e^{-dT}\) with \(d\) the number of already born designated particles, giving \(t/(t+d)\). The product telescopes over consecutive intervals between births. Substituting \(z_\ell=a_\ell+\ell\) yields the weakly decreasing indices in (1). Multiplying by \(p!\) counts ordered tuples. All stages, including infinite-horizon entry \(s=0\), obey this formula.

For \(s>0\), let \(Z\) count the survivors at this stage's end, put \(F_p=E[(Z)_{\underline p}]=s E[(Q)_{\underline p}]/(s+p)\), and let \(L=\sum_{a=s+1}^m1/a=EX_i\). Then
$$
 D_p:=\operatorname{Cov}(X_i,(Z)_{\underline p})
 =F_p\left[\frac p{s+p}-L\right]+\frac{F_{p+1}}{s+p}.
 \tag{2}
$$
For a fixed tuple of \(p\) surviving particles, its own contribution to \(X_i\) is \(pT\), and a distinct initial particle contributes conditional mean \(1-e^{-T}\) given horizon \(T\). Before subtracting the mean product the two contributions are thus \(pE[(Q)_{\underline p}]s/(s+p)^2\) and \(E[(Q)_{\underline{p+1}}]s/[(s+p)(s+p+1)]\), respectively.

## Tilting stage two and propagating the future covariance matrix

Take \(m\ge3\), set \(s=m-2\), and tilt the law by \(e^{zX_2}/E e^{zX_2}\) near zero. Primes below mean derivatives at zero. The future dynamics are unchanged conditional on the second stage's ending population \(Z\). Write \(G=1/[m^2(m-1)]\). At the second stage \(Q=1+\operatorname{Bernoulli}((s+1)/(s+2))\). Therefore
$$
 F_1=s[1/(s+1)+1/(s+2)],\quad
 F_2=2s(s+1)/(s+2)^2,\quad F_3=0 .
$$
Formula (2) yields \(D_1=-sG,\ D_2=-2s/(s+2)^3\).

For a later stage of rate \(t=s-1,\ldots,0\), let \(f_t,g_t\) be the first two factorial moments of its entry population under the tilted law. Set \(A_t=f_t/(t+1)\), \(U_t=g_t/[(t+1)(t+2)]\). Integrating the unchanged exponential horizon for \(t>0\) and adding the next birth gives
$$
 A_{t-1}=A_t+1/t,\qquad U_{t-1}=U_t+2A_t/(t+1).
$$
For the original, untilted law \(A_t=L_t=\sum_{a=t+1}^m1/a\). As in the direct stage covariance calculation, for any such input law the rate-\(t\) stage's variance is \(V_t=2U_t+2A_t/(t+1)-A_t^2\), and its covariance with *any* later stage equals \(C_t=U_t+A_t/(t+1)-A_t^2\). At \(t=0\) the expression \(C_0\) is only an algebraic abbreviation and the variance formula still holds.

At entry into \(s-1\) the count is \(Z+1\), so
$$
 A'_{s-1}=D_1/s=-G,\qquad U'_{s-1}=(D_2+2D_1)/[s(s+1)].
$$
The displayed \(F_1,D_1,D_2\) give \(C'_{s-1}=G/s\) by substitution. The two stage recurrences keep \(A'_t=-G\), and give \(C'_{t-1}-C'_t=G/[t(t+1)]\). Hence
$$
 C'_t=G/(t+1),\qquad V'_t=2G[1/(t+1)-L_t].
$$
Differentiating the variance of any weighted future sum gives its third mixed cumulant with \(X_2\). With a weight \(w_t\) indexed by the future stage's rate, this reads
$$
 \frac1G\kappa\!\left(X_2,\sum_t w_t X_{m-t},\sum_t w_t X_{m-t}\right)
 =\sum_{t,u=0}^{s-1}\frac{w_t w_u}{\max(t,u)+1}
  +\sum_{t=0}^{s-1}\left[\frac1{t+1}-2L_t\right]w_t^2 .
 \tag{3}
$$

For the actual future square matching weights \(w_t=1/(m-t)\), rational evaluation gives the displayed fraction at \(m=12\). The companion exact script checks (3) against a separate original-queue recurrence and cubic polarization. For eventual positivity the first sum in (3) is at least \((H_m-3/2)^2/m\), with \(H_m=\sum_{a=1}^m1/a\). Further,
$$
 \sum_{i=3}^m\frac{L_{m-i}}{i^2}\le(2H_m+4)/m.
$$
For \(i\le m/2\) use \(L_{m-i}\le2i/m\). For \(i>m/2\) use \(i^{-2}\le4/m^2\) and \(\sum_{i=1}^m L_{m-i}=m\). Dropping the other positive diagonal contribution in (3) leaves a lower bound \([(H_m-3/2)^2-4H_m-8]/m\) for the quantity scaled by \(1/G\), positive for all sufficiently large \(m\).
