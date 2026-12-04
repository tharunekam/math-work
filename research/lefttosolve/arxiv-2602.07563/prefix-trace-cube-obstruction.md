# A negative cubic trace coefficient in the nested-prefix basis

Take the \(m\)-stage death queue, write \(X_i\) for its integrated population in stage \(i\), and let \(Z_a=\sum_{i=1}^a X_i\). Matching weights \(w_i=mn/[k(n-k+i)]\) decrease with \(i\), so their stage-weight vector is a nonnegative linear combination of prefix indicators. A possible cubic trace proof would establish nonnegativity on every polarized triple of nested prefix indicators. This comparison fails, already for \(m=22\):
$$
 \kappa(Z_2,Z_{11},Z_{22})=\frac{1177652297}{613434261440},
 \qquad
 2\sum_{i=1}^{2}\sum_{h=1}^i\left(\frac{h}{m-i+h}\right)^3
 =\frac{93997}{49305564}.
$$
The cumulant exceeds the polarized pole budget by \(31591397/2366103579840>0\). These are the two sides of the proposed upper-cumulant comparison, since the three profiles overlap only on stages one and two. The full harmonic matching profile is a particular weighted sum of many such coefficients.

## A formula for an arbitrary later triple with earliest prefix two

Let \(s=m-2\), \(L=1/(s+1)+1/(s+2)\), \(G=1/[(s+1)(s+2)^2]\). For integers \(0\le B\le C\le s\), put \(J_B=\sum_{t=s-B+1}^{s}1/t\), with \(J_0=0\). Then
$$
 \kappa(Z_2,Z_{2+B},Z_{2+C})-\kappa_3(Z_2)
 =G\left[-\frac{2(B+C)}m+(C-B)J_B-2BL\right].
 \tag{1}
$$

The first stage's reward is the winning time of a two-clock race. It is independent of the winner and of all future stage rewards by memorylessness; if the particle dies first, the rest of the stage has zero reward. Thus all mixed cumulants involving \(X_1\) and another stage vanish.

For a later stage \(j\ge3\), one has \(\kappa(X_2,X_2,X_j)=-2G/m\), as follows. Let \(Q=1+\operatorname{Bernoulli}((s+1)/(s+2))\) be the entry count in stage two, let \(Z\) be its ending survivors, and put \(f=E Q,\ g=E[(Q)_{\underline2}]\). By the future conditional-mean identity, the desired cumulant is \(\kappa(X_2,X_2,Z)/s\). Direct integration over the rate-\(s\) horizon gives
$$
 E[X_2^2 Z]=\frac{2f s}{(s+1)^3}
 +g\left[\frac{2s}{s+1}+\frac{2s}{(s+1)^2}
              -\frac{2s}{s+2}-\frac{4s}{(s+2)^2}\right].
$$
Indeed for a specified ending survivor its reward equals the horizon \(t\). Another particle's conditional first and second rewards are \(1-e^{-t}\) and \(2[1-(1+t)e^{-t}]\). There are at most two particles here. Subtract \(E[X_2^2]E Z+2L\operatorname{Cov}(X_2,Z)\), with \(E[X_2^2]=2f/(s+1)^2+2g/[(s+1)(s+2)]\), \(E Z=sL\) and \(\operatorname{Cov}(X_2,Z)=-sG\). Dividing by \(s\) simplifies to the asserted \(-2G/m\).

For one marked \(X_2\) and two later stages use the tilted covariance calculation in stage-factorial-moments-and-third-obstruction.md, SHA-256 22dbb311a014e20b60efdb43525ec89a3cf91561c746cd865c27a174f3397240. Its off-diagonal entry for two future rates \(t,u\) is \(G/(\max(t,u)+1)\); the diagonal entry is \(2G[(t+1)^{-1}-L_t]\), with \(L_t=\sum_{v=t+1}^m1/v\). Sum this array over the rectangular range of the first \(B\) and first \(C\) later stages. There are \(B+C-2j+1\) pairs with earlier stage number \(2+j\), \(1\le j\le B\), before the additional diagonal correction. Meanwhile
$$
 \sum_{j=1}^B L_{s-j}=BL+\sum_{j=1}^B\frac{B-j+1}{s-j+1}.
$$
The resulting rectangular sum is \(G[(C-B)J_B-2BL]\). Adding the two earlier repeated contributions gives (1).

The ordinary single-prefix marginal is a product of exponential transforms with scales \(h/(m-a+h)\), \(1\le h\le a\). In particular \(\kappa_3(Z_2)=2[(m-1)^{-3}+(2/m)^3]\), and the amount in the polarized pole budget beyond this is exactly \(2/m^3\). Use \(B=9,C=20\) in (1) for the displayed exact counterexample. Independently, extracting Taylor coefficients through order three from the original first-event recurrence and polarizing in the three variables gives the same cumulant.

This failure persists at arbitrarily large sizes. For \(C=s\) and \(B=\lfloor s/2\rfloor\), one has \((C-B)J_B\ge B/2\ge s/4-1/2\), \(2(B+C)/m<3\) and \(2BL<2\). The bracket in (1) therefore exceeds \(s/4-11/2\). For \(s\ge32\) this exceeds \(2\), while \(2/(m^3G)=2(m-1)/m<2\). Thus the polarized trace-cube coefficient is negative for every such \(m\). This is separate from the historical negative *lower*-cumulant coefficient involving one \(Z_3\) and fourteen \(Z_6\)'s in the seven-stage queue.
