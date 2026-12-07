# A bounded-count arithmetic characterization of a positive derivative

Let \(x\in(0,1)\) be nonattained by any finite Euler product. Fix \(0<a<\beta<1\) with \(\beta>30/43\). Partition \([a,\beta]\) into finitely many intervals \(A_i=[a_i,b_i]\) with \(b_i/a_i<1.1\), taking a disjoint convention at endpoints. Put \(\lambda_i=\log(b_i/a_i)\). For a squarefree integer \(m\) let \(N_i(m)\) count its prime factors with \(\log p/\log H\in A_i\). There exists a fixed integer \(K=K(a,\beta,\{A_i\})\) such that the following characterization holds. Write
\[
 \pi_0=\prod_i\Pr\{\operatorname{Pois}(\lambda_i)<K\}.
\]
For any \(d\ge0\), the ordinary totient-ratio CDF has derivative \(d\) at \(x\) if and only if, for both \(\sigma=\pm1\), the following finite-prefix tests tend to zero as real \(H\to\infty\):
\[
 \sup_{0\le u\le3}\left|
 \frac{H}{\log H}\sum_{\substack{m\ {\rm squarefree},\; P^+(m)\le H^\beta\\
                N_i(m)<K\ \forall i\\
                0<\sigma(\varphi(m)/m-x)\le u/H}}\frac1m
       - e^\gamma\beta x d\,\pi_0\,u\right|\longrightarrow0.            \tag{1}
\]
At any \(H\) the supremum is determined by the two endpoints and the finitely many jumps and their one-sided limits. All tested labels have at most \((K-1)\#\{A_i\}\) factors above \(H^a\). Nothing is imposed on factors below \(H^a\). Thus a positive derivative at \(3/4\) can equivalently be proved or excluded by two signed profile tests on this entirely finite bounded-count family. For \(d=0\) the sums are positive and nested in \(u\), so testing only \(u=3\) suffices. The statement is a characterization; neither limit is evaluated here.

## Probability form and the fixed-power input

Use \(Y=-\log X\), \(y=-\log x\), \(L=xd\), \(h=H^{-1}\), \(\mu=\operatorname{Law}(Y)\), \(\nu=\operatorname{Law}(Y_{\le H^\beta})\). Write \(\nu_{\rm lo},\nu_{\rm hi}\) for its nonnormalized restrictions to the all-low event in (1) and its complement. On bounded windows around \(x\), each finite atom has mass
\[
 V(H^\beta)/\varphi(m)
  =(1+o(1))e^{-\gamma}/(\beta x\,m\log H)
\]
uniformly. The local coordinate change and (1) therefore imply
\(\nu_{\rm lo}(y+hI)/h\to L\pi_0 |I|\) for each fixed log interval \(I\subset[-2,2]\). Conversely such convergence for every fixed bounded interval gives (1) by monotonicity on a finite grid. The necessity argument below gives convergence on all fixed bounded intervals.

We use the proved convolution inverse bounds from fixed-power-one-shell-converse.md. Put \(\Lambda=\nu*\operatorname{Law}(Y_{>H})\), \(v=V(H)/V(H^\beta)\to\beta\), and \(k_\beta=\beta^{-1}-1<1\). If \(I_h^\pm\) are the half-windows ending or starting at \(y\) and \(M^*(s)=\sup_{r\ge s,\pm}\mu(I_r^\pm)/r\), the inverse identity with comparison density \(L'\) is
\[
 \mu-L'\,du=v(\Lambda-L'\,du)-\mathcal R*(\mu-L'\,du).
\]
Its remainder with \(L'=0\) on \(I_h^\pm\) is bounded by \(h[(k_\beta+\epsilon)M^*(2h)+o(1)]\) for any fixed \(\epsilon>0\). If \(M^*\) is bounded and
\(E=\limsup_{h\downarrow0}\max_\pm|\mu(I_h^\pm)/h-L|\), its signed remainder has limiting normalized absolute value at most \(k_\beta E\). For a true derivative \(E=0\), that result also gives \(\nu(y+hI)/h\to L|I|\) for all bounded fixed \(I\). Its only prime density range needed here is the stated \(\beta>30/43\).

## High-count factorial bounds with a small signed coefficient

For sufficiently large \(K\) the following two estimates hold for fixed bounded fine intervals. On \(I\subset[-2,2]\), uniformly in the choice of such a fixed interval as far as the leading constants are concerned, one has
\[
 \begin{split}
  h^{-1}\nu_{\rm hi}(y+hI)&\le \rho_K M^*(2h) \quad(H\text{ sufficiently large}),\\
  \limsup_H |h^{-1}\nu_{\rm hi}(y+hI)-L(1-\pi_0)|I||&\le \rho_K E
            \quad\text{if }M^*\text{ is bounded},
 \end{split}                                                            \tag{2}
\]
where \(\rho_K\to0\) for the fixed bins. The first bound follows from the positive binomial majorant in low-count-derivative-bootstrap.md, summed over the bins. Its residual law is the finite prefix \(\nu\); on coarse radii \(Cj/Q\gg h\), \(Q\ll H^\beta\), compare this law to the full law by independently taking the post-prefix tail to be \(\le1/Q\), an event of probability tending to one.

For the signed bound, expand the union of high events by inclusion–exclusion over nonempty sets \(S\) of bins. In an intersection all bins in \(S\) have high counts. For fixed \(j_i\ge K\), let \(J=\sum_{i\in S}j_i\) and consider the factorial measure weighted by \(\prod_{i\in S}\binom{N_i}{j_i}\). Its normalized window mass, less \(L|I|\prod_i\lambda_i^{j_i}/j_i!\), has limiting absolute value at most
\[
            E\,C(J+1)\prod_{i\in S}\frac{C_1^{j_i}}{j_i!},            \tag{3}
\]
for constants \(C,C_1\) independent of these fixed integers. Here and below the onset in \(H\) need not be uniform in the integers.

To verify (3), Palm-delete the selected labels. In dyadic cells for the lowest bin in \(S\), there are \(j_{i_0}\) variables available for the many-prime local kernel of high-factorial-all-cutoff-tangents.md. Fix all higher inserted positions temporarily. Their combined shift has magnitude \(O(J/Q)\), \(Q\) the minimum dyad. The normalized model density of the sum at scale \(1/Q\) is the smooth continuous density \(f\) of one minimum dyad convolved with probability laws and translated. Its integral is one, its support is bounded by \(C_2J\), and its derivative has \(L^1\)-norm at most \(\|f'\|_1\), independent of \(J\). The finite-prefix coarse law integrated against this profile may be replaced by the full law with \(o(1)\) error after scaling by \(Q\): all bits up to \(Q/2\) remain, and the late-tail comparison applies to compact Lipschitz profiles under the assumed local upper bound. For each fixed \(J\) the supports and Lipschitz norms are uniform over the dyads and specified higher positions. Integration by parts against \(Q(\mu-L\,du)\) in the rescaled coordinate costs at most \((E+o(1))C_2J\|f'\|_1\), since each signed cumulative from \(y\) is bounded by \((E+\epsilon)\) times its distance at the sampled radii, then \(\epsilon\downarrow0\). The fine interval contributes its length, bounded by four here. For sharp fine intervals sandwich by smooth weights of integrals tending to that length, so the leading bound is uniform also for small fixed endpoint perturbations.

Smooth dyadic partitions of unity have bounded total odds in each bin, independently of \(j_i\); the limiting total of the exact odds is \(\lambda_i\). The bounded number of dyads hitting a bin endpoint costs \(O(1/\log H)\) for that variable, by the same positive majorant. Restoring distinctness and zero bits is precisely the repeated-label bound of high-factorial-all-cutoff-tangents.md: if enough distinct lowest-bin variables remain they still smooth, with fixed positive integral jump multiplicities, and each additional odds saves a positive power of \(H\). Otherwise the lost number of distinct lowest-bin variables is at least \(K-m_0\), where \(m_0\) is the fixed lower threshold for that bin's Fourier kernel. Choose \(K>m_0+2/a\), uniformly over the finitely many bins; the extra odds are then \(o(h)\) even with no local estimate. Repeating/reselecting only higher positions retains all the lowest-bin smoothing variables. These collision errors disappear for every fixed tuple of orders. Dividing by the factorials and summing the dyad bounds proves (3).

For one bin use the binomial expansion
\[
 {\bf1}_{N\ge K}=\sum_{j=K}^N(-1)^{j-K}\binom{j-1}{K-1}\binom Nj .
\]
Truncation has absolute error bounded by the absolute first omitted term. Indeed for \(N\ge K\), expand \((1-t)^{N-K}\) with its Taylor remainder in the beta integral \((N)_K\int_0^1 t^{K-1}(1-t)^{N-K}dt/(K-1)!=1\). For intersections, truncate the finite product one factor at a time, bounding other factors by one or by their absolute truncated expansions. For any fixed truncations the factorial moment limits/limsup bounds above apply; the factorial denominators dominate \(\binom{j-1}{K-1}\le2^j\) and make the first omitted terms tend to zero after taking \(H\to\infty\). This order of limits does not assume a uniform-in-order Fourier estimate. The ordinary comparison series is precisely the independent Poisson high-intersection probability. The sum of all the error bounds (3) over the finite inclusion–exclusion and over orders \(j_i\ge K\) is \(E\rho_K\) with \(\rho_K\to0\). This proves (2). It also proves the same signed assertion for arbitrary fixed bounded \(I\), with a constant depending on its size.

## Both directions

If the derivative is \(d\), \(E=0\). Subtract the second bound (2) from the actual finite-prefix limit given by the fixed-power input. This proves the asserted low-count profile limit for all bounded \(I\), hence (1).

Conversely assume (1). First the full upper density is bounded. In the inverse inequality for \(L'=0\) restrict the independent post-\(H\) tail to shifts \(\le h/2\); the finite-prefix window is then contained in a fixed enlargement inside \([-2,2]\). Its all-low part is \(O(h)\) by hypothesis and its high part is bounded by (2). For shifts \(>h/2\) use \(\mathbb E Y_{>H}\ll h/\log H\) and the same tail comparison as in the cited inverse proof. Explicitly an independent full post-\(H^\beta\) tail is \(\le h\) at constant cost by suppressing \(H^\beta<p\le H\) and controlling the later tail, so \(\nu([y-r,y+r])\ll_\beta(r+h)M^*(2h)\) for \(r\ge h\). Integration costs \(o(h)M^*(2h)\). We obtain
\[
 \max_\pm \mu(I_h^\pm)/h\le C+(k_\beta+\rho_K+\epsilon+o(1))M^*(2h).
\]
Choose \(K\) large enough that the coefficient is strictly below one, and induct on decreasing dyadic ranges of \(h\) to bound \(M^*\).

Now \(E<\infty\). For any fixed \(0<\delta<1/4\), the contribution from post-\(H\) tails \(>\delta h\) to \(\Lambda(I_h^\pm)\) is \(o(h)\) by the boundedness just obtained. For smaller tails sandwich between the finite-prefix intervals expanded/contracted by \(\delta h\). Apply the known low limits and (2) there. This gives
\[
 \limsup_H\max_\pm |\Lambda(I_h^\pm)/h-L|
       \le \rho_K E+O(\delta L).
\]
The signed inverse bound yields \(E\le (k_\beta+\beta\rho_K)E+O(\delta L)\). Let \(\delta\downarrow0\). The strict contraction forces \(E=0\); the two-sided derivative of the ratio CDF is \(d=L/x\). This establishes the equivalence for every fixed nonattained centre. The reciprocal sum in (1) does not presume independence between the bounded-count predicate and a fine hit.
