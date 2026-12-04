# A uniform negative-real tube through −1/8 for every saturated rectangle

For every integer \(n\ge k\ge2\), consider the physical minimum size-\(k\) matching on a \(k\times n\) unit-exponential board and normalize \(u=z/n\). For every \(0<A\le1/8\),
\[
                     |u+A|\le 10^{-5}A \quad\Longrightarrow\quad F(z)\ne0.       \tag{1}
\]
Together with the established absolute origin disk \(1/512\) on all saturated rectangles this gives an absolute positive-width complex neighborhood of the closed segment \([-1/8,0]\) at all such dimensions, including every square. The argument uses all physical queue paths. It leaves the rest of the negative diameter and the general full disk open.

## Labels with cumulative endpoints

Orient the horizon side at \(m=k\). Write \(d=n-k,\ w_l=n/(d+l),\ a_l=1-u w_l,\ K_l=1/a_l\). The final infinite horizon supplies \(X_k=K_k\); conditioning on all previous independent horizons \(T_l\sim{\rm Exp}(k-l)\), the one-label physical transforms satisfy \(X_i=K_i+(X_{i+1}-K_i)e^{-a_iT_i}\). Thus
\[
 X_i/K_k= b_i(u)+\sum_{j=i+1}^k [b_j(u)-b_{j-1}(u)]\exp[-\sum_{l=i}^{j-1}a_lT_l],
 \qquad b_l(u)=K_l/K_k .
\]
The normalized label chooses an endpoint \(J_i=i\) of mass \(b_i(u)\), or \(J_i=j>i\) of mass \(b_j(u)-b_{j-1}(u)\). Its occupied interval is \([i,J_i)\). These unconditioned endpoint masses are denoted by \(\rho_i^u\). For a subset \(S\) of the labels put \(N_l=\#\{i\in S:i\le l<J_i\}\) and \(q_l=(k-l)/a_l,\ 1\le l<k\). Introduce arbitrary nonnegative real backgrounds \(\nu_l\) and the finite partition
\[
 Z_S(\nu)=\sum_{(J_i)_{i\in S}}\prod_{i\in S}\rho_i^u(J_i)
                        \prod_{l<k}(q_l+\nu_l+N_l)^{-1}.                    \tag{2}
\]
Independence and the exponential Laplace integral give \(F(z)=K_k^k(\prod_{l<k}q_l)Z_{[k]}(0)\). These identities hold first at negative real references and then by the displayed rational expressions for nearby complex \(u\). Fix \(0<A\le1/8\), \(|u+A|\le10^{-5}A\); the \(q_l\) have positive real part.

Use \(q_l^0,b_l,\rho_i\) at \(u=-A\). Their exact forms give
\[
 \begin{aligned}
 b_l &= (1+A)(d+l)/(d+l+An),\qquad 1-b_l=A(k-l)/(d+l+An),\\
 (q_l^0)^{-1}&=(1+A)/(k-l)+A/(d+l),\\
          l(1-b_l)/q_l^0&= A l/(d+l)\le A,\qquad q_l^0\ge (1+2A)^{-1}\ge4/5 .     \tag{3}
 \end{aligned}
\]
For \(i\le l<k\), \(\rho_i(J_i>l)=1-b_l\). At our complex perturbation, \(|q_l/q_l^0-1|<10^{-4}\) and every \(|\rho_i^u(j)/\rho_i(j)-1|<10^{-3}\). Indeed the factors \(d+l-un\) and \(1-u\) change relatively by at most \(10^{-5}\); a nonempty mass equals \((1-u)(-u)n/[(d+j-un)(d+j-1-un)]\), and an empty one equals \((1-u)(d+i)/(d+i-un)\). These relative estimates are uniform even at the earliest labels.

## Simultaneous deletion bounds

Let \(B=5/4\). We prove that every (2) is nonzero, each of its normalized single-label marginals satisfies
\[
                  \sum_{j>l}|\Pr(J_i=j)|\le B(1-b_l)\qquad(i\le l<k),            \tag{4}
\]
and its consecutive background ratios \(T_{S,l}(\nu)=Z_S(\nu+\mathbf e_l)/Z_S(\nu)\) obey
\[
 |T|\le1,\qquad -\log|T|\le \frac{5/4}{q_l^0+\nu_l},\qquad
                 |\arg T|\le .43[-\log |T|].                                  \tag{5}
\]
The argument in (5) is principal. The empty partition is the nonzero product of the empty-site denominators. Its (5) follows from the factorial calculation below with \(N_l=0\).

Suppose (5) holds at smaller sizes. Delete label \(i\). Up to its common deleted partition, its marginal masses before normalization are \(\rho_i^u(j)D_j\), with
\[
        D_i=1,\qquad D_j=Z_{S-\{i\}}(\nu+\mathbf1_{[i,j)})/Z_{S-\{i\}}(\nu).
\]
The successive ratios \(D_{j+1}/D_j\) are exactly the smaller-system \(T\)'s at shifted nonnegative backgrounds. Their moduli are at most one, and every phase increment has modulus bounded by .43 times its actual logarithmic attenuation. Use a uniform quantile \(v\in[0,1]\) for the real bare law \(\rho_i\) and write \(J(v)\) for its endpoint; the distribution function at \(l\ge i\) is \(b_l\). Choose \(j_*=J(1/2)\). Put \(W(v)=|D_{J(v)}/D_{j_*}|\), \(t(v)=|\log W(v)|\), and \(M=\int_0^1 W(v)\,dv\). Then \(M\ge1/2\) and the unwrapped relative phase is bounded by \(.43t(v)\). For \(J>j_*\), \(W=e^{-t}\), so its contribution to \(\int Wt^2\) is at most \(2/e^2<.28\), since this set has measure at most a half.

If \(J<j_*\), then \(j_*>i,\ d+j_*-1<D_0=An/(1+2A)\), by the definition of the median. Summing (3) from \(J\) to \(j_*-1\) gives
\[
 \sum_{l=J}^{j_*-1}(q_l^0)^{-1}
 \le A+A[1+\log(D_0/(d+J))]
 \le A[2+\log(1/v)].
\]
For the first partial fraction use \((1+A)D_0/(n-D_0)=A\). For the second use the integral comparison for a decreasing harmonic sum and \(d+J\ge1\). Finally \(b_J\ge v\) implies \(d+J\ge Anv/(1+A-v)\). By (5) we have \(t(v)\le a[2+\log(1/v)]\), \(a=5/32\). Here \(W=e^t\), so even integration over the entire unit interval bounds this early contribution to \(\int Wt^2\) by
\[
 a^2e^{2a}\left[\frac4{1-a}+\frac4{(1-a)^2}+\frac2{(1-a)^3}\right]< .47 .
\]
At \(J=j_*\) the contribution is zero. Thus \(\int Wt^2<.75\). Rotate the mass sum by the phase of \(D_{j_*}\). Since \(\cos x\ge1-x^2/2\) and the bare mass perturbation is below \(10^{-3}\), its absolute value is at least
\[
 |D_{j_*}|\left[(1-10^{-3})M-\tfrac12(.43)^2(.75)\right]
                     > .85\, |D_{j_*}|M .
\]
This proves nonvanishing of \(Z_S\). For (4), the magnitude \(|D_j|\) decreases with \(j\). Therefore the \(|D_j|\)-tilted real bare law has upper tails at most the corresponding \(\rho_i\) upper tails, by oppositely ordered covariance. The absolute normalized complex tail is at most \(1.001/.85\) times that real upper tail, strictly within (4). The singleton argument applies with each \(i\in S\).

It remains to recover (5) at the new size. Freeze any chosen endpoints: the other labels have exactly the smaller law (2) with their occupancy intervals added to \(\nu\). For each \(r\ge1\), sequential conditioning on distinct endpoints and summation in absolute value using (4) yield
\[
       |\mathbb E_S (N_l)_{\underline r}|\le[B\,l(1-b_l)]^r .
\]
The first marginal uses (4) just proved at the current size, all subsequent ones use the induction hypothesis at their new backgrounds. Fix \(Q=q_l+\nu_l,\ Q_0=q_l^0+\nu_l\). Since increasing this one denominator gives \(T=1-g,\ g=\mathbb E_S[(Q+1+N_l)^{-1}]\), the exact finite Newton expansion gives
\[
 (Q+1)g=\sum_{r\ge0}\frac{(-1)^r\mathbb E_S (N_l)_{\underline r}}
                                      {(Q+2)^{\overline r}} .
\]
All degrees beyond the number of labels vanish. This equality follows from the forward differences of the reciprocal function, so it also holds for complex \(Q\). Each factor in the denominator has modulus at least \((1-10^{-4})Q_0\). By (3),
\[
 |(Q+1)g-1|\le \frac{s}{1-s},\qquad s=\frac{BA}{1-10^{-4}}
                                  \le .15627 .
\]
Also \(|(Q_0+1)/(Q+1)-1|<.00011\). Thus \(g=(1+e)/(Q_0+1)\) for some \(|e|\le E=.19\). In particular \(T\) is in the disk with positive center \(Q_0/(Q_0+1)\) and relative radius \(E/Q_0\). This gives \(|T|<1\),
\[
  -\log|T|\le\log\frac{Q_0+1}{Q_0-E}
       \le\frac{1+E/(1-E/Q_0)}{Q_0} <\frac{5/4}{Q_0}.
\]
The maximal argument is at most \(\arcsin(E/Q_0)\le(E/Q_0)/\sqrt{1-(E/Q_0)^2}\). On the other hand \(-\log|T|\ge\log[(Q_0+1)/(Q_0+E)]\ge(1-E)/(Q_0+(1+E)/2)\). Since \(Q_0\ge4/5\), the ratio of these bounds is at most
\[
  \frac{E[1+(1+E)/(2Q_0)]}{(1-E)\sqrt{1-(E/Q_0)^2}} < .43.
\]
This proves (5), closing the induction for arbitrary backgrounds and subsets. Equation (2) now proves (1). For example every point of \([-1/8,-1/1024]\) has a zero-free disk of radius at least \(10^{-5}/1024\); the previously proved origin disk covers the remainder. The width is absolute.