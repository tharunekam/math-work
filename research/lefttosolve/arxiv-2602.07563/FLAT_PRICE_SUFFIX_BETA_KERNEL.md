# Exact beta kernel for a constant-price suffix of the physical queue

Consider the finite-horizon death queue with horizon side \(m>k\), arbitrary earlier prices through stage \(J<k\), and identical remaining spectral prices \(a\) at stages \(J+1,\ldots,k\). When one particle is alive for \(ds\) in such a stage its transform earns \(e^{a\,ds}\). Denote the true incoming survivor polynomial by \(E_J(y)=\mathbb E[e^{\text{earlier reward}}(1+y)^{Q_J}]\), with the earlier terminal horizon included. Put \(b=k-J,\ g=m-k,\ \alpha=1-a,\ p_a=a/(1-a)\). For \(0\le a<1\) the terminal physical evaluation is
\[
 \frac{(b+g-1)!}{(b-1)!(g-1)!}\,\alpha^{-b-1}
 \int_0^1 q^{g/\alpha-1}(1-q)^{b-1}(1-aq)\,
                 E_J(p_a(1-q))\,dq.                           \tag{1}
\]
As a rational identity in the suffix price it extends to complex \(a\) wherever regular. The formula treats an arbitrary incoming polynomial by linearity.

At the start of the suffix a particle is born immediately. The \(b-1\) later births and the final censoring event are the first \(b\) order statistics of \(b+g-1\) independent rate-one exponentials. Indeed the successive spacings have rates \(m-J-1,\ldots,m-k\), exactly the queue horizons. The remaining lifetimes of the incoming particles and those of the newborns are independent unit exponentials. With \(T\) the terminal event put \(p=e^{-T}\). Its density is \(\frac{(b+g-1)!}{(b-1)!(g-1)!}\,p^{g-1}(1-p)^{b-1}\). Conditional on \(p\), the \(b-1\) intermediate birth coordinates \(t=e^{-s}\) are the ordered uniform samples on \([p,1]\). The conditional transform of a particle born at \(t\), and censored at \(p\), is \(\alpha^{-1}(1-a(p/t)^\alpha)\). Each of the \(Q_J+1\) initial particles has \(t=1\). Integrating one later birth, before dividing by the uniform interval length, gives
\[
  \alpha^{-1}\int_p^1(1-a(p/t)^\alpha)\,dt=(1-p^\alpha)/\alpha .
\]
This equality is continuous at zero price. The later-birth product is symmetric so the ordering of these labels makes no difference. The \(Q_J\) initial factors substitute \(p_a(1-p^\alpha)\) into \(E_J\), and the extra immediate birth gives \((1-ap^\alpha)/\alpha\). Substituting \(q=p^\alpha\) yields (1).

Because \(E_J\) is a polynomial, each monomial of degree \(d\) in its expansion at zero contributes the explicit multiplier
\[
 p_a^d\left[\mathrm B(g/\alpha,b+d)-a\,\mathrm B(g/\alpha+1,b+d)\right]
\]
inside the prefactor of (1). The second beta parameter is an integer, proving rationality and justifying continuation without a complex contour substitution.

At \(J=0\), \(E_0=1\), beta-function cancellation gives the especially simple formula
\[
                   F_{\mathrm{flat}}(a)=\prod_{j=1}^k\frac{g+j}{g+(1-a)j}.
\]
For example (1)'s beta difference is \(\mathrm B(g/\alpha,b)[1-a(g/\alpha)/(g/\alpha+b)]\); the factor \(\alpha\) from this bracket cancels the extra inverse \(\alpha\) in (1). This gives the Laplace transform of a sum of independent exponentials of means \(j/(g+j)\). For \(g=0\) every tag lives its full lifetime and the transform is \((1-a)^{-k}\).

This exact boundary operator isolates the constant-price part of a finite suffix. For the actual matching prices \(a_j=mnu/[k(n-k+j)]\), the remainder \(a_j-a_k=a_k(k-j)/(n-k+j)\) vanishes at the endpoint. A uniform bound on its effect inside the beta kernel would be needed to remove the logarithmic loss in the current all-board disk proof.
