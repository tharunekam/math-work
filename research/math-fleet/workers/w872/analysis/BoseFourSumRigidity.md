# Four-sum rigidity of Fourier-uniform integer \(B_3\) sets

Let \(A\subseteq[0,N-1]\cap\mathbb Z\), \(m=|A|\), along a sequence with \(m\to\infty\). Suppose \(A\) is \(B_3\), allowing repeated summands, and
\[
 \frac{m^3}{N}\longrightarrow\lambda\in(0,\infty),\qquad
 \max_{1\le j<N}\left|\sum_{a\in A}e(ja/N)\right|=o(m),\quad e(s)=e^{2\pi i s}.
\]
A **simple seed** consists of two disjoint four-element subsets of equal integer sum. Write an ordered seed as \((a_1,\ldots,a_8)\), with signs \(\sigma=(1,1,1,1,-1,-1,-1,-1)\). Take \(c=2\lambda\) and \(\delta=\lambda/2000\). For all sufficiently large members of the sequence and every \(A'\subseteq A\) obtained by erasing at most \(\delta m\) marks,
\[
 \sum_{\text{ordered simple seeds in }A'}
   \left|\sum_{i=1}^8\sigma_i v(a_i)\right|^2
 \ \ge\ c\,m^4\min_{b,k\in\mathbb R}
        \sum_{a\in A'}|v(a)-b-ka|^2                                  \tag{1}
\]
for every real function \(v\) on \(A'\). The norm on the right is an **unnormalized** sum. For unordered seeds divide the left and the constant by \(2(4!)^2\).

In particular, the true simple four-sum relations have real rank exactly \(|A'|-2\). On the cubic Bose–Chowla sets this gives robust integer-affine rigidity at order four. Every injection into an integer interval shorter by a fixed factor breaks linearly many label-disjoint simple seeds. Order three cannot force affine behavior on a \(B_3\) set, since its equal three-term multisets coincide. The argument treats existing higher-order identities on specified sets; the coefficient-one upper bound for all integer \(B_3\) sets remains open.

Equivalently, for sets in a compact positive range of cubic densities, loss of rank after \(o(m)\) erasures forces a nonprincipal cyclic Fourier coefficient of size \(\Omega(m)\) along any sequence with this rank loss. Otherwise a subsequence of vanishing relative bias and convergent positive cubic density would obey (1).

## Moving from cyclic frequencies to integer sums

Put \(S(\theta)=\sum_{a\in A}e(a\theta)\), \(D(\theta)=(m/N)\sum_{n=0}^{N-1}e(n\theta)\), and \(E=S-D\) on \(\mathbb R/\mathbb Z\). We have \(\|E\|_\infty=o(m)\) even between the cyclic frequency samples.

Indeed the empirical measures of \(a/N\) tend weakly to Lebesgue measure on the circle by the cyclic Fourier assumption and trigonometric approximation. Since Lebesgue measure has no endpoint atom the same holds for intervals in \([0,1]\). Fix \(0<\epsilon<1/4\) and use a smooth cutoff \(\chi\), equal to one on \([\epsilon,1-\epsilon]\) and supported inside \((0,1)\). Removing \(1-\chi\) from the sum defining \(E\) costs \(O(\epsilon m)+o_\epsilon(m)\) uniformly in the frequency. Write \(N\theta=j+\tau\), \(j\in\mathbb Z\), \(|\tau|\le1/2\). The periodic extensions of \(\chi(x)e(\tau x)\) have uniformly bounded sums of absolute Fourier coefficients for fixed \(\epsilon\), by integrating twice by parts. Each Fourier mode of this cutoff multiplies a cyclic coefficient of \(1_A-m/N\); the principal coefficient is zero and all others have size \(o(m)\). The cutoff contribution is \(o_\epsilon(m)\). Take the limsup of \(\|E\|_\infty/m\) and then let \(\epsilon\) tend to zero.

Use probability measure in all circle norms. For a real vector \(v\) put \(V(\theta)=\sum_{a\in A}v(a)e(a\theta)\). Integer \(B_3\) gives the weighted restriction bound
\[
 \|V\|_6^6\le 6\left(\sum_{a\in A}|v(a)|^2\right)^3.
\]
In the sixth moment, after fixing the first ordered triple, the other triple is a permutation of its multiset. Each surviving product equals the product of the three squared weights, with at most six orders. In particular \(\|S\|_6=O(\sqrt m)\). Parseval gives \(\|D\|_2^2=m^2/N\), while \(\|D\|_\infty\le m\); hence \(\|D\|_6^6\le m^6/N=O(m^3)\).

## The full ordered relation form

Begin with every ordered equality of two four-term sums, including repetitions and overlaps. Its Gram form \(Q_A(v)\) sums \(|\sum_i\sigma_i v(a_i)|^2\) over such octuples. Normalize \(\sum_a v(a)^2=m\). In the expansion of the square, distinguish the slot with itself from two different slots. Different slots can still contain the same mark. Keeping them in the full form avoids any independence assumption about repeated labels.

For the self term of a slot \(i\), fix \(a_i=a\). Its coefficient is the Fourier coefficient of the signed product of seven copies of \(S\) or \(\overline S\) at \(-\sigma_i a\). Here a positive slot contributes \(S\), a negative one \(\overline S\). Replace the seven factors by \(D,\overline D\) one at a time. The absolute error per coefficient is at most \(o(m)\,O(\sqrt m)^6=o(m^4)\) by Hölder, uniformly in the pin. Multiplying by the squared weights and summing costs \(o(m^5)\).

For two distinct slots \(i,j\), pin both with weights but sum over their marks. The term is \(\sigma_i\sigma_j\) times an integral with two factors \(V\) or \(\overline V\) and six unweighted factors \(S\) or \(\overline S\). Replace just these six by their model factors. In each telescoping term take \(E\) in \(L^\infty\), one other unweighted factor in \(L^\infty\), and the two weighted and four remaining unweighted factors in \(L^6\). Since \(\|V\|_6\le 6^{1/6}\sqrt m\), each error is
\[
 o(m)\cdot O(m)\cdot O(\sqrt m)^6=o(m^5),
\]
uniformly over all such \(v\). The finite sum over slots preserves this bound.

For any residual slot set, denote by \(h\) the probability density of the sum of its signed independent uniform \([0,1]\) coordinates. For \(r=6,7\) such slots the coefficient of the corresponding discrete \(D\)-product at integer \(s\) is
\[
 \frac{m^r}{N}\big[h(s/N)+O_r(1/N)\big]                            \tag{2}
\]
uniformly for the relevant pins. For example reflect each negative grid coordinate \(j\) to \(N-1-j\). For resulting ordinary sum \(w\) the count is \(\sum_{\ell=0}^r(-1)^\ell\binom r\ell\binom{w-\ell N+r-1}{r-1}\), with each summand zero for \(w<\ell N\). Dividing by \(N^{r-1}\) gives the usual density \(\sum_\ell(-1)^\ell\binom r\ell(w/N-\ell)_+^{r-1}/(r-1)!\) with error \(O_r(1/N)\) on the bounded scaled range. Reflection shifts the continuum argument by at most \(r/N\), absorbed by the bounded derivative of this density. These densities are continuous and bounded.

Let \(h_i,h_{ij}\) denote the residual densities after removing respectively one slot or two distinct slots. Define
\[
 d(x)=\sum_i h_i(-\sigma_i x),\qquad
 K(x,y)=\sum_{i\ne j}\sigma_i\sigma_j h_{ij}(-\sigma_i x-\sigma_j y).
\]
The model self coefficient has size \(m^7/N\); the model kernel multiplying each ordered pair of marks has size \(m^6/N\). Thus the continuum form on the following probability-normalized space is multiplied by \(\lambda_m=m^3/N\) when the raw energy is divided by \(m^5\).

## The continuum gap

On \(L^2[0,1]\) the operator \(T\) has multiplication part \(d\) and integral kernel \(K\). Its quadratic form is the integral over all eight real coordinates with \(\sum_i\sigma_i x_i=0\) of \(|\sum_i\sigma_i v(x_i)|^2\). More precisely integrate the seven free coordinates against Lebesgue measure and retain them if the determined eighth lies in \([0,1]\). Expanding this integral gives exactly \(d,K\) above. In particular \(T\) is bounded, self-adjoint and positive. The seven-variable density after fixing a positive slot is positive on \((-4,3)\), and after a negative slot it is positive on \((-3,4)\). The arguments tested by \(x\in[0,1]\) are compactly inside these intervals. Hence the continuous function \(d\) is bounded below by a positive constant. The integral operator with continuous kernel \(K\) is compact.

The kernel is precisely the affine functions. Indeed disintegrate independent uniform quadruples by their common sum \(s\), whose density \(p_4\) is positive on \((0,4)\). The energy is twice the integral of \(p_4(s)^2\) times the conditional variance of the sum of the four \(v\)-values. At zero energy, \(\sum_{j=1}^4v(x_j)=g(\sum_{j=1}^4x_j)\) for almost every quadruple and some measurable \(g\). For almost every admissible \((x,y,z,w,t)\), applying this identity to \((x+t,y,z,w)\) and \((x,y+t,z,w)\) makes their sums equal. Each pullback of the exceptional set has measure zero by Fubini. Thus for almost every small \(t\), \(v(x+t)-v(x)\) is constant for almost every admissible \(x\). Denote that constant by \(\kappa(t)\). Near zero it has a smooth representative obtained by integrating \(v(x+t)-v(x)\) against a smooth compactly supported unit-mass function. Against any compactly supported smooth \(\psi\), divide the increment identity by \(t\) and let good \(t\) tend to zero. This gives \(-\int v\psi'=\kappa'(0)\int\psi\), so the distributional derivative is constant and \(v\) is affine almost everywhere. Conversely every affine function has zero energy.

There is \(\gamma>0\) with \(\langle v,Tv\rangle\ge\gamma\|v\|_2^2\) on the orthogonal complement of \(1,x\). Otherwise take normalized vectors there with energies tending to zero. Positivity and boundedness imply \(Tv\to0\) in norm. Along a weakly convergent subsequence the compact integral parts converge strongly. The identity \(dv=Tv-Kv\) and the bounded inverse of multiplication by \(d\) then imply strong convergence to a unit vector both in the kernel and orthogonal to it, a contradiction.

### The exact continuum gap

The bottom of the spectrum on the affine orthogonal complement is exactly \(\gamma=151/45\). Write \(p_j\) for the density of a sum of \(j\) independent uniform \([0,1]\) variables, \(w(x)=x(1-x)\), \(R v(x)=v(1-x)\), and let \(A_6\) be the integral operator with kernel \(p_6(3+y-x)\). Reflection of the negative slots, and the symmetry \(p_j(t)=p_j(j-t)\), give
\[
 d(x)=8p_7(3+x),\qquad T=M_d+24A_6R-32A_6 .
\]
Here \(M_d\) denotes multiplication by \(d\); there are 24 ordered distinct-slot pairs with matching signs and 32 with opposite signs. Expanding the cardinal spline on \(3\le3+x\le4\) gives
\[
 d(x)=\frac{151}{45}+\frac83 w(x)+w(x)^2+\frac29w(x)^3.
\]
Indeed multiply \(((x+3)^6-7(x+2)^6+21(x+1)^6-35x^6)/6!\) by eight. Both \(A_6\) and \(M_d\) commute with reflection, so it suffices to treat even and odd functions about \(1/2\) separately. Their projections preserve orthogonality to the affine subspace.

For even \(v\perp1,x\), the integral part is \(-8A_6\). Put \(F_2(x)=\int_0^x(x-t)v(t)\,dt\). Both \(F_2\) and \(F_2'\) vanish at the endpoints. In this integral one may subtract from \((x-t)_+\) its linear interpolant \(x(1-t)\) in the \(t\)-variable. The absolute residual is the Dirichlet Green function \(G(x,t)=\min(x,t)[1-\max(x,t)]\), which has integral \(w(t)/2\) in \(x\). Hence Cauchy–Schwarz gives
\[
 \|F_2\|_1^2\le \tfrac14\left(\int_0^1 w(t)|v(t)|\,dt\right)^2
 \le\tfrac1{24}\int_0^1 w(t)|v(t)|^2\,dt.
\]
The fourth derivative of \(p_6\) is continuous, piecewise linear, supported on \([0,6]\), and has values \(0,1,-4,6,-4,1,0\) at its integer knots. This follows by differentiating the cardinal spline formula. Integrating twice in each variable yields \(|\langle v,A_6v\rangle|\le6\|F_2\|_1^2\). The loss from the integral part is at most \(2\int w|v|^2\).

For odd \(v\perp1,x\), the integral part is \(-56A_6\). Such a \(v\) is also orthogonal to every quadratic since \((t-1/2)^2\) is even. Put \(F_3(x)=\int (x-t)_+^2 v(t)\,dt/2\), with \(t\in[0,1]\). The function and its first two derivatives vanish at both endpoints. After zero extension, \(F_3'''=v\) on \(\mathbb R\) with \(v\) also extended by zero. Differentiating the spline in the distributional sense gives \(p_6^{(6)}(s)=\sum_{j=0}^6(-1)^j\binom6j\delta(s-j)\). Integrating three times in each variable gives the kernel \(-p_6^{(6)}(3+y-x)\). Only the diagonal \(y=x\) contributes, with coefficient 20. The lines \(y-x=\pm1\) meet the square only at a single point each, and all other knots are disjoint from it. Equivalently the translated zero-extended \(F_3\)'s have zero integral of their product at every nonzero integer shift. Thus
\[
 \langle v,A_6v\rangle=20\int_0^1|F_3(x)|^2\,dx .
\]
In the kernel defining \(F_3\) one may subtract the quadratic \(x(x-t)(1-t)/2\) in \(t\). The absolute residual is \(G(x,t)|x-t|/2\). Its squared norm with weight \(1/w(t)\), integrated in both variables, is \(1/1800\): integration over \(x\ge t\) gives \(t(1-t)^4/120\) and the other half gives its reflection. Weighted Cauchy–Schwarz therefore gives \(\|F_3\|_2^2\le (1/1800)\int w|v|^2\). The loss from the odd integral part is at most \((1120/1800)\int w|v|^2\).

Both losses are bounded by the excess of \(d\) over \(151/45\). This proves the lower gap. To see sharpness, choose unit \(L^2\) functions on intervals \([0,\epsilon]\) orthogonal to \(1,x\) and take \(\epsilon\downarrow0\). The diagonal part approaches \(d(0)\), whereas the absolute value of the bounded-kernel contribution is at most \(\|K\|_\infty\|v\|_1^2\le\epsilon\|K\|_\infty\).

## Transfer to actual labels

Sort the marks \(a_1<\cdots<a_m\). Embed the vector \(v\) by putting its \(j\)th value on the \(j\)th interval of length \(1/m\). Denote this function by \(U_v\) and the analogous step function with values \(a_j/N\) by \(X_m\). Then \(\|U_v\|_2^2=m^{-1}\sum v(a)^2=1\). Interval equidistribution and continuity of the uniform distribution function give \(\|X_m-x\|_\infty\to0\), by a finite partition with arbitrarily small mesh.

The model multiplication function and integral kernel on the whole unit interval are \(d(X_m(x))\) and \(K(X_m(x),X_m(y))\). They converge uniformly to \(d(x)\) and \(K(x,y)\); their operators converge in norm. Their form on a step function uses \(1/m\) in its single sum and \(1/m^2\) in its double sum. Formula (2), the telescoping estimates, and \(\sum|v(a)|\le m\) consequently yield, uniformly on the normalized vectors,
\[
 m^{-5} Q_A(v)=\lambda_m\langle U_v,TU_v\rangle+o(1).
\]
In the original coordinates impose \(\sum v(a)=\sum a\,v(a)=0\). The functions \(U_v\) are orthogonal to \(1,X_m\), so \(|\langle U_v,x\rangle|\le\|x-X_m\|_2=o(1)\). Their projections on the fixed two-dimensional affine subspace tend uniformly to zero. The continuum gap proves \(Q_A(v)\ge c_1m^5\) for these normalized vectors, and hence \(Q_A(v)\ge c_1m^4\sum v(a)^2\) for arbitrary vectors orthogonal to the affine modes. All true relations annihilate the modes exactly. Here \(c_1\) can be chosen as any fixed constant less than \(\lambda\gamma\) for all sufficiently large members of the sequence.

## Simple seeds and arbitrary erasures

Any equality with a common mark across sides has identical multisets by cancellation and \(B_3\), hence has zero relation vector. Bound the effect of a repeated mark on one side by fixing a slot and its value \(a\), and designating one of the twelve pairs of positions on the same side as repeated. If the pin is on the repeated side, that quadruple has at most \(m^2\) possibilities. Choose one opposite mark in \(m\) ways and recover the remaining triple in at most six orders. If the pin is on the other side, the repeated quadruple has at most \(m^3\) possibilities and the pinned side again has at most six completions. Thus each pin is in at most \(72m^3\) such rows. By \(|\sum_i\sigma_i v(a_i)|^2\le8\sum_i v(a_i)^2\), discarding all repeated rows costs \(O(m^3)\sum v(a)^2\).

For \(r\) erased marks and \(v\) on the retained marks extend \(v\) by zero. For a fixed retained slot-value to occur in a discarded row, another specified slot must contain one of those \(r\) marks. Each such pin pair leaves at most \(\int|S|^6\le6m^3\) ordered completions at its required lag, for every choice of signs. Counting the eight slots and seven companion slots and using the same square bound shows the loss is at most \(2688\,r m^3\sum v(a)^2\). Orthogonality to \(1,a\) on the retained marks passes to the zero extension. By the exact continuum gap the full normalized lower coefficient is at least \(151\lambda/45-o(1)\). For \(r\le\lambda m/2000\), removal of repetitions and erased marks leaves coefficient at least \((151/45-2688/2000)\lambda-o(1)=(2263/1125)\lambda-o(1)\), which exceeds \(2\lambda\) eventually. Subtract the least-squares affine function on the retained marks to obtain (1).

For the intact sets the normalized ordered gap converges exactly to \(151\lambda/45\). For the upper bound choose normalized affine-orthogonal vectors supported on the first \(\lfloor\sqrt m\rfloor\) marks; such vectors exist as soon as three marks are available. The associated unit step functions have supports of measure \(O(m^{-1/2})\) near zero, so their diagonal energies tend to \(d(0)\) and their bounded-kernel contributions tend to zero. The uniform transfer for the full form applies, and simple-seed energy cannot increase on discarding rows. The lower bound follows from the full gap and the \(O(m^3)\) operator cost of discarding nonsimple rows.

For the **unordered** simple-seed Gram matrix, divide by \(2(4!)^2\). Its least positive eigenvalue divided by \(m^4\) thus tends to \(151\lambda/51840\). The finite integer certificates for cubic Bose sets give the following comparison at \(\lambda\to1\). Each row gives a strict lower and a weak upper bound for the normalized eigenvalue; both endpoints use denominator \(1048576\). [Finite spectral verifier](../turnpike/verify_seed_spectral_gap.py)

| \(q\) | Simple seeds | Rank | Lower numerator | Upper numerator |
|---:|---:|---:|---:|---:|
| 19 | 272 | 17 | 710 | 711 |
| 31 | 4,953 | 29 | 1,385 | 1,386 |
| 43 | 37,515 | 41 | 2,029 | 2,030 |
| 61 | 245,988 | 59 | 2,293 | 2,294 |

## Integer Bose sets and compression

For cubic Bose–Chowla labels \(m=q,\ N=q^3-1\), cyclic \(B_3\) implies integer \(B_3\) and Katz's bound \(2\sqrt q\) gives the required bias. These inputs and their hypotheses are given in [BoseExchangeRobustness.md](BoseExchangeRobustness.md). In fact the gcd and compression conclusions below hold for every sequence under the hypotheses of (1) after a sufficiently small fixed fraction of deletions.

In the full interval, if all retained marks are equal modulo some prime \(p\), then \(p\le (N-1)/(|A'|-1)=O(N/m)\). The uniform real-frequency estimate at \(1/p\) gives \(|S(1/p)|\le o(m)+O(mp/N)=o(m)\). But deleting at most \(\delta m\) phases and leaving \(|A'|\) identical phases would force \(|S(1/p)|\ge(1-2\delta)m\). Thus the retained differences have gcd one. An integer-valued affine function of the retained integer labels has integer slope by Bézout's identity, then integer intercept. If an injected image has diameter at most \((1-\epsilon)N\), both endpoint windows of width \(\epsilon N/4\) retain a mark after deleting sufficiently few (depending on \(\epsilon,\delta\)) old labels, by equidistribution. The surviving preimage has larger diameter. An injective integer-affine restriction is impossible there, so (1) supplies a broken simple seed. Delete its eight marks and repeat; this gives \(\Omega_\epsilon(m)\) broken seeds on disjoint supports.

More generally, suppose an integer-valued realization \(f\) satisfies \(|f(a)-s_N a-\beta_N|\le B\) for every \(a\in A\), with \(B>0\) fixed and \(N\operatorname{dist}(s_N,\mathbb Z)\to\infty\). Then \(\Omega_{\lambda,B}(m^5)\) ordered simple seeds break. This includes any fixed slope strictly between zero and one, with arbitrary bounded label-specific perturbations.

Indeed let \(ka+b\) be the least-squares affine fit of \(f\). The regression slope of the bounded errors on \(a/N\) is \(O(B)\) because the empirical variance of \(a/N\) tends to \(1/12\). It follows that \(k=s_N+O(B/N)\), hence \(N\operatorname{dist}(k,\mathbb Z)\to\infty\). Uniform real-frequency completion and the geometric sum give
\[
 |S(k)|\le o(m)+O\!\left(\frac m{N\operatorname{dist}(k,\mathbb Z)}\right)=o(m).
\]
As \(f(a)\) is an integer, \(|e(ka+b)-1|\le2\pi|ka+b-f(a)|\). Therefore
\[
 \frac1m\sum_{a\in A}|f(a)-ka-b|^2
 \ge \frac{2-2\operatorname{Re}(e(b)S(k)/m)}{4\pi^2}
 \ge \frac1{2\pi^2}-o(1).
\]
Inequality (1) now gives energy \(\gg_\lambda m^5\). Each broken ordered simple seed contributes at most \((8B)^2\), since its affine part cancels. Division gives the claimed number of broken identities.
