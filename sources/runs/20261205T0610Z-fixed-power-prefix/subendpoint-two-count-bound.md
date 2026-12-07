# Positive derivative forces both finite counts below the endpoint power

Use the independent prime marks \(B_p\), \(w(p)=\log(p/(p-1))\), \(Y=\sum_p B_pw(p)\), and the half-window conventions of the w28 fixed-power paper. Write \(Y_K=\sum_{p\le K} B_pw(p)\), \(\theta=30/43\), \(Z=1/h\), and \(A^{(\beta)}_\pm(h)=h^{-1}\Pr(Y_{Z^\beta}\in y+hI_\pm)\), where \(I_-=[-1,0)\) and \(I_+=[0,1]\).

Suppose the full logarithmic CDF has derivative \(L>0\) at \(y\). For every fixed \(1/2<\beta\le\theta\), **each** half-window satisfies

\[
 L\left[1-\frac{1}{2\beta}\log\!\left(\frac{2\theta-1}{2\beta-1}\right)\right]_+
 \ \le\ \liminf_{h\downarrow0} A^{(\beta)}_\pm(h)
 \ \le\ \limsup_{h\downarrow0} A^{(\beta)}_\pm(h)
 \ \le\ \frac{\theta}{\beta}L .
\]

The lower bound is positive for \(\beta\) above the unique solution of \(2\beta=\log((2\theta-1)/(2\beta-1))\) in \((1/2,\theta)\), approximately \(0.56398515\). In particular at \(\beta=3/5\) it is \((1-(5/6)\log(85/43))L\), approximately \(0.432124L\). The endpoint paper supplies the true limit at \(\theta\). This estimate below \(\theta\) supplies bounds.

## The coarse intervals seen by a deleted prime

Put \(K=Z^\theta\) and let \(\nu_K\) denote the law of \(Y_K\). Uniformly along \(u\to0\), \(K\to\infty\), \(Ku\ge1/3\),

\[
 \nu_K([y-u,y])=(L+o(1))u. \tag{1}
\]

Indeed the independent tail \(W_K=Y-Y_K\) has mean \(O(1/(K\log K))\). Thus \(\Pr(W_K>\epsilon u)=o_\epsilon(1)\). A prefix hit and \(W_K\le\epsilon u\) put \(Y\) in \([y-u,y+\epsilon u]\), giving the upper bound \(((1+\epsilon)L+o_\epsilon(1))u\). For the reverse bound take \(J=[y-(1-\epsilon)u,y]\), with \(0<\epsilon<1\). For \(p>K\), \(w(p)\le 2/K\le6u\). Markov's inequality and deletion of a prime mark give

\[
 \Pr(Y\in J,\ W_K>\epsilon u)
 \le \frac{1}{\epsilon u}\sum_{p>K}\frac{w(p)}{p-1}\Pr(Y\in J-w(p))
 \ll_{L,\epsilon}\frac{1}{K\log K}=o_\epsilon(u).
\]

Here \(J-w(p)\subset[y-7u,y+u]\), whose mass is \(O_L(u)\) by the derivative. On the remaining full hits in \(J\), the prefix lies in \([y-u,y]\). Letting \(\epsilon\) decrease to zero proves (1), with uniformity by the same bounds. All tail estimates used here follow from the prime-counting upper bound and partial summation.

## The intervening primes

Take \(P=Z^\beta\), \(\beta<\theta\), \(I=I_-\) or \(I_+\), and \(N=\sum_{P<p\le K}B_p\). Write \(E_K=\{Y_K\in y+hI\}\), \(E_P=\{Y_P\in y+hI\}\). Deleting marked primes gives

\[
 R:=\Pr(E_K,N>0)\le\sum_{P<p\le K}\frac1{p-1}
             \nu_K(y+hI-w(p)). \tag{2}
\]

For a given \(v\) in this integral, put \(u=y-v\). If any prime contributes, then \(w(p)\in u+hI\), \(u>0\), and \(q=(1-e^{-u})^{-1}\) lies between \(P/2\) and \(2K\) for all sufficiently large \(Z\). Indeed \(hK\to0\), \(w(p)\asymp1/p\), and the endpoint perturbation changes \(p\) by \(O(hp^2)=o(p)\). The real interval allowed for \(p\) has length \((1+o(1))h q^2\) before clipping to \((P,K]\), uniformly since \(q\to\infty\), \(hq=o(1)\) and \(|I|=1\). Every allowed prime has odds \((1+o(1))/q\). The Brun–Titchmarsh upper bound \(2H/\log H\) for the number of primes in any interval of length \(H\) therefore bounds the odds by

\[
 (2+o(1))h\,k_Z(u), \qquad k_Z(u)=q/\log(q^2/Z).
\]

Rounding the endpoints costs a relative \(o(1)\), since \(q^2/Z\gg Z^{2\beta-1}\). This bound holds for either choice of endpoints.

On \(a=w(2K)\le u\le b=w(P/2)\) the function \(k_Z\) decreases in \(u\), and \(uk_Z(u)=O_\beta(1/\log Z)\). Throughout this interval \(Ku\ge1/3\) and \(u\to0\) uniformly. Integrate \(k_Z\) by parts against \(J_K(u)=\nu_K([y-u,y])\). Replacing \(J_K(u)\) by \(Lu\) using (1) costs \(o(1)\), since the endpoint terms are \(O_L(1/\log Z)\) and \(\int_a^b u(-k_Z'(u))\,du\le a k_Z(a)+\int_a^b k_Z(u)\,du=O_\beta(1)\). Possible atoms at the endpoints cost at most the corresponding endpoint bounds. Finally

\[
 \int_a^b k_Z(u)\,du
 =\int_{P/2}^{2K}\frac{dq}{(q-1)\log(q^2/Z)}
 \longrightarrow \frac12\log\!\left(\frac{2\theta-1}{2\beta-1}\right).
\]

Substitution in (2) gives \(\limsup R/h\le L\log((2\theta-1)/(2\beta-1))\). The argument used the derivative for the coarse intervals and works unchanged for every individual band \(Z^s<p\le Z^t\) with \(1/2<s<t\le\theta\), giving the bound \(L\log((2t-1)/(2s-1))\) for its upper-cutoff hit probability with at least one intervening prime, divided by \(h\). This bound does not require a limit of the half-count at exponent \(t\).

For a fixed partition \(\beta=s_0<s_1<\dots<s_n=\theta\), let \(R_j\) be this hit probability at upper cutoff \(Z^{s_j}\) with a prime in \((Z^{s_{j-1}},Z^{s_j}]\). Write \(g(s,t)\) for the avoidance probability in \((Z^s,Z^t]\). Partitioning by the highest occupied band gives the exact identity

\[
 A^{(\theta)}_\pm =g(\beta,\theta) A^{(\beta)}_\pm
          +\sum_{j=1}^n g(s_j,\theta) R_j/h .
\]

Each avoidance factor tends to \(s/\theta\) at \(g(s,\theta)\), by Mertens. Nonnegativity and \(A^{(\theta)}_\pm\to L\) give the upper bound. For the lower bound take the lower limit, then let the mesh tend to zero. The upper bound for the loss in \(\beta\liminf A^{(\beta)}_\pm\) is \(L\) times the limit of the Riemann sums

\[
 \sum_j s_j\log\!\left(\frac{2s_j-1}{2s_{j-1}-1}\right)
 \ \longrightarrow\ \int_\beta^\theta\frac{2s}{2s-1}\,ds
 =\theta-\beta+\frac12\log\!\left(\frac{2\theta-1}{2\beta-1}\right).
\]

Subtracting this loss from \(\theta L\), dividing by \(\beta\), and using nonnegativity proves the claimed lower bound. At \(\beta=\theta\), use the endpoint theorem directly.

## Which squarefree integers must supply both counts

Fix \(\beta\) in the positive range and put \(x=e^{-y}\), \(r_m=\varphi(m)/m\), and \(\delta_m=|\log(r_m/x)|\). A given squarefree \(m\) contributes probability \(\prod_{p\le P}(1-1/p)/\varphi(m)\) precisely when \(P^+(m)\le h^{-\beta}\) and its signed log ratio falls in the chosen half-window. At any attained centre the centre atom itself grows like \(1/(h\log(1/h))\) in the normalized upper count. The finite derivative assumption and the upper bound thus exclude attained centres.

Let \(S\) be any family of squarefree integers for which the following near-centre series is finite, with a fixed sufficiently small \(\eta>0\):

\[
 \sum_{\substack{m\in S\\0<\delta_m<\eta}}
   \frac1{\varphi(m)\delta_m\log^2(1/\delta_m)}<\infty.
 \tag{3}
\]

It may include both signs. Near \(x\) this summand is asymptotic to \(1/(|\varphi(m)-xm|\log^2(2\varphi(m)/|\varphi(m)-xm|))\). In particular the paper's summable signed arithmetic sectors qualify wherever their hypotheses apply. A countable union of sectors requires a bound on the total series of that union.

Write \(A_{\pm,S}^{(\beta)}\) for the contribution from \(S\). By Mertens' upper bound and Tonelli,

\[
 \int_0^\eta A_{\pm,S}^{(\beta)}(h)\frac{dh}{h\log(1/h)}
 \ll_\beta\sum_{\substack{m\in S\\0<\delta_m<\eta}}
 \frac1{\varphi(m)}\int_{\delta_m}^{\eta}
        \frac{dh}{h^2\log^2(1/h)}<\infty .
\]

The integral for \(m\) is \(O(1/(\delta_m\log^2(1/\delta_m)))\), by differentiating \(1/(h\log^2(1/h))\) for \(\eta<e^{-4}\). The cutoff can only decrease this integral, since a term can contribute only for \(\delta_m\le h\le (P^+(m))^{-1/\beta}\) (use \(P^+(1)=1\)). Thus on each moving annulus \(e^{-CT}<h<e^{-T}\), \(C>1\) fixed, the two contributions from \(S\) have integral tending to zero as \(T\to\infty\). The annulus has measure \(\log C\) for \(dh/(h\log(1/h))\).

If the derivative \(L>0\) existed, then for each fixed amount strictly below the positive lower bound in the theorem, both signed counts from the complement of \(S\) would exceed that amount simultaneously, outside a set of annular measure tending to zero. This follows from Markov's inequality and the pointwise lower limits for both complete counts. In \(r_m\) coordinates the necessary integers on the two sides satisfy \(x<r_m\le xe^h\) and \(xe^{-h}\le r_m\le x\), respectively. The controlled fixed-support and signed-defect families do not exhaust these integers. The earlier short-interval upper bounds constrain individual prime insertions, while the distribution of the remaining weighted parents in both windows at the same radii is still required.

This derivation uses the w28 endpoint half-window implication, the prime-mark deletion identity, the classical Brun–Titchmarsh bound, Mertens' product formula and the prime-counting upper bound. It yields a necessary inequality on a hypothetical positive derivative. It is a paper argument and has no separate Lean verification.
