# An inverse-logarithmic physical disk at every dimension and rank

For the minimum size-\(k\) matching on an \(m\)-by-\(n\) independent exponential board let \(u=kz/(mn)\). If \(m>k\), let \(H=1+\log(m/(m-k))\). The physical transform is nonzero on the closed disk
\[
                    |u|\le (100000 H)^{-1}.
\]
One may use the larger dimension for \(m\). Every feasible board therefore has a zero-free disk \(|u|\le[100000(1+\log(k+1))]^{-1}\), using the stronger established square disk when \(m=n=k\). This improves the inverse-square logarithm in [finite-horizon log transport](FINITE_HORIZON_LOG_TRANSPORT.md).

## The survivor polynomial and the degree-one coefficient

Use the physical survivor polynomial \(E_j\), its exact transport equation, and the [marked prefix estimate](UNIFORM_MARKED_PREFIX_CLUSTER.md). Set \(U=|u|>0\), \(\nu=m-j\), \(\tau_j=mnu/[k(n-k+j)]\), \(p_j=\tau_j/(1-\tau_j)\), and \(\gamma_j=(1-\tau_j)/\nu\). Stop the prefix at \(J=\lfloor m/48\rfloor\). If \(k\le J\), its zero-free mark disk already contains the terminal mark zero. Otherwise on each finite stage \(J<j\le k\),
\[
 |\tau_j|\le\delta=48U,\quad
 R_j=2mU/j\le96U,\quad
 \|p_j-p_{j-1}\|\le R_{j-1}-R_j\quad(j\ge J+2).
\]
For the last inequality use \(|\tau_j-\tau_{j-1}|\le mU/[j(j-1)]\), and \((1-\delta)^{-2}<2\). The displacement relative to the preceding radius satisfies
\[
 e_j=|p_j-p_{j-1}|/R_{j-1}\le [2(1-\delta)^2j]^{-1}\le 0.501/j .
\]

The central value satisfies \(E_j(p_j)=(1+p_j)E_{j-1}(p_j)\). Where the preceding mark disk is certified this is nonzero. Write \(L_j(w)=\log(E_j(p_j+w)/E_j(p_j))\) and \(G(w)=\log(E_{j-1}(p_j+w)/E_{j-1}(p_j))\) near zero, with zero constants. Set \(D=w\partial_w\), \(\|P\|_r=\sum|P_d|r^d\), \(B_j(r)=\|D L_j\|_r\), and \(b_j=|L'_j(0)|/\nu\). The transport identity is
\[
 (1+\gamma_jD)L_j=G+\log(1+(1-\tau_j)w)+X-\log(1+X),\qquad X=\gamma_j D L_j .
\]
Since \(X-\log(1+X)\) starts at degree two,
\[
 (1+\gamma_j)L'_j(0)=G'(0)+1-\tau_j.
\]
Let \(h_{j-1}\) bound \(B_{j-1}(r)/[(\nu+1)r]\) through the preceding complete mark disk. At a shift \(\Delta=p_j-p_{j-1}\), each degree \(d\ge2\) contributes at most \(d|[w^d]L_{j-1}|R_{j-1}^{d-1}e_j\) to the new derivative. Therefore
\[
 |G'(0)|\le(\nu+1)(b_{j-1}+e_jh_{j-1}),\qquad
 \|DG\|_r\le(\nu+1)h_{j-1}r\quad(0\le r\le R_j).
\]
The second inequality is the usual translation estimate on the entire series. At the first stage \(j=J+1\), all roots of the degree-\(\le J\) polynomial \(E_J\) have modulus \(>1/3\), so \(|G'(0)|\le4J\) and \(\|DG\|_r\le4Jr\) since \(1/3-|p_j|-R_j>1/4\). This case uses \(e_j=0,\ b_J=h_J=4J/(m-J)\le4/47\); these are initial bounds. Thus
\[
 b_j\le(1+\delta/\nu)(b_{j-1}+e_j h_{j-1})+2/\nu . \tag{1}
\]

## Retaining the extra damping above degree one

Provisionally assume \(B_j(r)\le152H\nu R_j\) on the radius under consideration. Then
\(\|X\|_r\le (1+\delta)152H R_j<0.147\), since \(U\le1/(100000H)\). The nonlinear derivative has coefficient norm at most
\(\frac{\|X\|_r}{1-\|X\|_r}|\gamma_j|\|D^2L_j\|_r\).
In the coefficientwise transport inequality the available linear weight is at least \(1+d\Re\gamma_j\). After absorbing the nonlinear term, the coefficient of \(\|D^2L_j\|_r\) is at least \(0.8/\nu\), since \(1-\delta-(1+\delta)0.147/(1-0.147)>0.8\). The source derivative contributes at most \(2r\). Crucially,
\[
 \|D^2L_j\|_r\ \ge\ 2 B_j(r)-\nu b_j r ,
\]
because \(d^2\ge2d\) for every \(d\ge2\). Consequently
\[
 \frac{B_j(r)}{\nu r}\le
 \frac{(\nu+1)h_{j-1}+2+0.8 b_j}{\nu+1.6}
 \le \max\{h_{j-1},(2+0.8 b_j)/0.6\}. \tag{2}
\]
Let \(W_j=3+\max_{J\le i\le j} b_i\). Equations (1) and (2), with \(h_{j-1}\le1.5 W_{j-1}\), give
\[
 W_j\le(1+\delta/\nu)(1+1.5e_j)W_{j-1}+2/\nu,\qquad h_j\le1.5W_j.
\]
Here \(h_j\) can be taken to be the right-hand maximum in (2). The bounds depend on earlier disks and the current first coefficient alone. They apply on each radius before the provisional barrier could be reached. Since \(\sum_{j=J+1}^k 1/(m-j)\le H\) and \(\sum_{j=J+2}^k 1/j\le \log(k/(J+1))<\log48\) for a nonempty sum, the product of the displayed multipliers is at most \(\exp(48/100000)\,48^{1.5(0.501)}<19\). The empty sum also satisfies the bound by \(\log48\). Thus \(W_j\le19(3+4/47+2H)<97H\), and \(h_j<145.5H\). This improves the provisional \(152H\) barrier strictly at every radius \(r\le R_j\).

Continuation from radius zero now gives zero-freeness on the entire current mark disk. A first polynomial zero on or inside it would force the absolute coefficient norm of the log derivative to diverge on approaching that radius. This allows induction through all finite stages. The final mark satisfies \(|p_k|\le(m/k)U/(1-\delta)<R_k\); hence \(F(z)=E_k(0)\ne0\). At zero the transform is one. For integer \(m>k\) one has \(m/(m-k)\le k+1\), and transposition permits the stated universal radius.
