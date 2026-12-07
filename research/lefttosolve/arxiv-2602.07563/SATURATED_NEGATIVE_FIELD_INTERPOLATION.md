# A saturated negative-diameter tube down to aspect 7/5

For a physical minimum size-\(k\) matching on a \(k\times n\) independent unit exponential board, write \(u=z/n\). For every \(n\ge7k/5,\ k\ge2\), and \(0<A\le1\), its exponential transform is nonzero in
\[
                         |u+A|\le10^{-8} A.                            \tag{1}
\]
For \(n\ge2k\) the relative radius can be taken to be \(10^{-5}\). With the known uniform origin disk these conclusions give uniform positive-width neighborhoods of the entire closed segment \([-1,0]\).

The more general criterion below applies at a fixed lower aspect \(r>1\) and \(0<A\le a\). Put
\[
 \kappa(r,a)=\sup_{0\le x\le1}
       \frac a{1+a}\frac{x+ar\log(1+x/(r-1))}{r-1+x}.                 \tag{2}
\]
If \(\kappa(r,a)<1\), a positive relative radius \(\eta(r,a)\) works in (1), with \(a\) in place of 1, for every \(n\ge rk\). Only (2) is needed. No stability conclusion for the entire physical disk is claimed.

## Enlarging the physical partition

Use the physical endpoint representation of SATURATED_NEGATIVE_REAL_TUBE.md or SATURATED_NEGATIVE_ASPECT_TUBES.md. For clarity let \(d=n-k,\ q_l=(k-l)/(1-un/(d+l))\) for \(l<k\), \(b_j(u)=(1-u)(d+j)/(d+j-un)\), and give label \(i\) the endpoint \(j=i\) with bare mass \(p_i^u(i)=b_i(u)\), or \(j>i\) with mass \(p_i^u(j)=b_j(u)-b_{j-1}(u)\). Its occupancy interval is \([i,j)\). The reference \(u=-A\) defines the real masses \(p_i\), distribution function \(b_l=(1+A)(d+l)/(d+l+An)\) at \(l\ge i\), and rates \(q_l^0>0\). We write \(b_*=(1+a)(r-1)/(r-1+ar)\), so \(b_i\ge b_*>0\). If \(|u+A|\le\eta A,\ \eta\le10^{-5}\), all bare nonzero masses and rates have relative errors of modulus at most \(\delta=10\eta\). These bounds follow immediately from the factors \(1-u,-u,d+j-un\) as in SATURATED_NEGATIVE_ASPECT_TUBES.md, independently of \(A\).

For each \(S\subseteq[k]\), background \(\nu_l\ge0\), and vector of real fields \(0<s_l\le1\), set
\[
 Z_S(\nu;s)=\sum_{(j_i)}\prod_{i\in S}p_i^u(j_i)
        \prod_{l<k}\frac{s_l^{N_l}}{q_l+\nu_l+N_l},\qquad
 N_l=\#\{i\in S:i\le l<j_i\}.
\]
The physical transform is \(F(z)=(1-u)^{-k}(\prod_{l<k}q_l)Z_{[k]}(0;\mathbf1)\). Its prefactors are nonzero in the indicated neighborhoods. Frozen intervals add to the backgrounds and contribute the corresponding external field factors, leaving all other labels in the same family.

We induct on the size of \(S\), showing simultaneous nonvanishing and the following representation for each site ratio and all backgrounds and fields:
\[
 T_l=\frac{Z_S(\nu+\mathbf e_l;s)}{Z_S(\nu;s)}
     =(1-h)+h v,\qquad 0<h<1,\quad |v|\le E .                          \tag{3}
\]
The real coefficient \(h\) may depend on \(l,S,\nu,s\). This freedom makes interpolation effective. Choose \(E\in(0,1)\) and \(\delta>0\) satisfying
\[
 E+\delta<b_*,\qquad \gamma=
 \delta+\frac{(E+2\delta)\kappa(r,a)}{1-(E+\delta)/b_*}
              \ \le\ \frac E{1+E}.                                     \tag{4}
\]
At a strict contraction \(\kappa(r,a)<1\), take \(E>0\) sufficiently small first, then \(\delta>0\) sufficiently small, to satisfy (4) strictly. At the empty system nonvanishing is immediate, and the interpolation proof below also gives (3) with zero occupancy.

## Conditional tail estimates near a real interval

Delete a label \(i\in S\), and work first at a fixed field. Its unnormalized endpoint law after the deletion is \(p_i^u(j)\prod_{t=i}^{j-1}s_t\,D_j\), where \(D_j=Z_{S\setminus\{i\}}(\nu+\mathbf1_{[i,j)};s)/Z_{S\setminus\{i\}}(\nu;s)\). The reference distribution \(P\) on the endpoints of this label has weights proportional to \(p_i(j)\prod_{t=i}^{j-1}s_t\). The field product decreases with \(j\), so \(P(i)\ge b_i\) and \(p=P(j>l)\le1-b_l\) for every \(l\ge i\), by oppositely ordered covariance. The common positive reference normalization cancels in every marginal.

By (3) applied to smaller systems at shifted backgrounds, \(D_j=c_j+(1-c_j)y_j\) for \(0<c_j\le1,\ |y_j|\le E\), where \(c_i=1\) and \(c_j\) decreases with \(j\). Indeed expand the product of successive (3), take \(c_j\) to be the product of the \(1-h\) terms, and bound every other term's disk-point product by \(E\). In particular \(|D_j|\le1\). Write \(z_j=p_i^u(j)/p_i(j)\). Then
\[
                 |z_jD_j-c_j|\le E(1-c_j)+\delta.                       \tag{5}
\]
The reference mean \(C=\mathbb E_P c_j\) is at least \(b_i\); thus the perturbed total \(M=\mathbb E_P z_jD_j\) differs from \(C\) by at most \(E(1-C)+\delta<C\). This gives current-system nonvanishing at every field before the ratio proof begins.

At a cutoff with \(p>0\), let \(t=\mathbb E_P[c_j\mid j>l]\). Monotonicity gives \(C\ge b_i+(1-b_i)t\) and \(0\le t/C\le1\). The true complex marginal \(\pi_i=\Pr_S(j_i>l)\), by (5) for the conditioned numerator and full denominator, obeys
\[
 \left|\frac{\pi_i}{p}-\frac tC\right|
 \le\frac{E[1-t+(t/C)(1-C)]+\delta(1+t/C)}
           {C-E(1-C)-\delta}
 \le \frac{E+2\delta}{b_i[1-(E+\delta)/b_*]}.                         \tag{6}
\]
For the last bound,
\[
 \frac{1-t+(t/C)(1-C)}C=\frac{C+t-2Ct}{C^2}\le\frac1{b_i}.
\]
The middle expression decreases in \(C\in[t,1]\), since its derivative has numerator \((2t-1)C-2t\le0\). At \(C=b_i+(1-b_i)t\), the inequality follows on expanding the nonnegative difference \(C^2-b_i(C+t-2Ct)=b_i^2t+(1-b_i)(1+b_i)t^2\). The perturbation contribution uses \(C\ge b_i,\ t/C\le1\). Zero tails need no estimate.

Summing (6) and using the real centers \(pt/C\in[0,p]\), the complex mean occupancy \(m=\mathbb E_S N_l\) is within
\[
   R_l=\frac{E+2\delta}{1-(E+\delta)/b_*}(1-b_l)
                              \sum_{i=1}^l b_i^{-1}                       \tag{7}
\]
of the real interval \([0,\mu_l]\), where \(\mu_l=l(1-b_l)\). All of these bounds hold when an additional field \(y^{N_l}\), \(0<y\le1\), is included.

## Interpolating one site

Let \(Z(y)\) denote the current partition after multiplying its site-\(l\) field by \(y\), relative to \(Z(1)\) at the original fields. Since it never vanishes for \(0<y\le1\), its logarithmic derivative \(yZ'(y)/Z(y)=m(y)\) exists and is continuous. Let \(M_l(y)\) be the projection of \(\Re m(y)\) onto the real interval \([0,\mu_l]\). This gives a continuous real function with \(0\le M_l(y)\le\mu_l,\ |m(y)-M_l(y)|\le R_l\). Define
\[
 H(y)=\exp\!\left[-\int_y^1 M_l(t)\,\frac{dt}{t}\right],\qquad
 h=\int_0^1 y^{Q_0}H(y)\,dy,\qquad Q_0=q_l^0+\nu_l .
\]
Then \(H\) increases with \(y\), \(0<H(y)\le1\) for \(y>0\), and \(0<h\le1/(Q_0+1)<1\).

Set \(Q=q_l+\nu_l\). A single denominator shift gives \(T_l=1-g\), with
\[
 g=\mathbb E[(Q+1+N_l)^{-1}]
   =\int_0^1 y^Q\,Z(y)/Z(1)\,dy .
\]
The integral identity follows termwise at \(\Re Q>0\). The logarithmic derivative of \(Z\) now shows
\[
 \left|\frac{y^Q Z(y)}{y^{Q_0}H(y) Z(1)}-1\right|\le y^{-v_l}-1,\qquad
 v_l=|Q-Q_0|+R_l,
\]
by the exponential series and \(|m(t)-M_l(t)|\le R_l\). Since \(H\) is increasing and \(y^{-v_l}-1\) decreasing, their covariance is nonpositive for the probability measure proportional to \(y^{Q_0}\,dy\). Hence, whenever \(v_l<Q_0+1\),
\[
 |g/h-1|\le\frac{\int_0^1 y^{Q_0}H(y)(y^{-v_l}-1)\,dy}{h}
            \le\frac{v_l}{Q_0+1-v_l}.                                  \tag{8}
\]
If \(v_l/(Q_0+1)\le\gamma\), then (4) and (8) give (3) with \(v=1-g/h\). This argument also covers the empty set by taking \(m=M_l=0\), without using a deletion.

It remains to bound (7) at each site. The exact identities \((1-b_l)/q_l^0=A/(d+l)\) and \(b_i^{-1}=[1+An/(d+i)]/(1+A)\) give
\[
 \frac{1-b_l}{q_l^0}\sum_{i=1}^l b_i^{-1}
 =\frac A{(1+A)(d+l)}
      \left(l+An\sum_{i=1}^l\frac1{d+i}\right).
\]
Each summand \((1-b_l)/(q_l^0b_i)\) increases in \(A\) and decreases in \(n\) at fixed \(k,l,i\), from the two factored identities. For \(n\ge rk\) bound at real \(n=rk,A=a\), then use \(\sum_{i=1}^l(d+i)^{-1}\le\log(1+l/d)\) and \(x=l/k\) to obtain (2). Since \(Q_0\ge q_l^0\), (4) and (7) give \(v_l/(Q_0+1)\le\gamma\). This closes the simultaneous induction for the entire field family.

## Explicit aspects

At \(a=1\), the sign of the derivative in (2) is the sign of \((r-1)+r[1-\log(1+x/(r-1))]\). For \(r=7/5\) and for \(r=2\) this is positive on \([0,1]\). Consequently the maxima are \((5/7+\log(7/2))/2<197/200\) and \((1/2+\log2)/2<3/5\), respectively. In the first case \(b_*=4/9\); take \(E=1/500,\ \delta=10^{-7}\) and hence \(\eta=10^{-8}\). In the second case \(b_*=2/3\); take \(E=1/10,\ \delta=10^{-4}\) and hence \(\eta=10^{-5}\). The accompanying rational checker verifies the logarithm bounds, derivative signs, and strict inequalities (4).
