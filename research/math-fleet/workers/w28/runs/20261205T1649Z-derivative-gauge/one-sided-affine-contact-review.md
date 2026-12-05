# One-sided affine approximation at interior totient-ratio centres

For \(s>0\), let \(F_s\) be the CDF of \(\prod_p(1-1/p)^{B_p}\), where the independent marks have odds \(s/(p-1)\). Write \(F=F_1\). For each \(x\in(0,1)\), each \(\ell\in\mathbb R\), either sign \(\sigma\), and every \(\beta>6600/3481=1.8960068945\ldots\),

\[
\limsup_{h\downarrow0}
 \frac{|F_s(x+\sigma h)-F_s(x)-\ell\sigma h|}{h^\beta}=\infty .
\]

In particular a finite second-order Peano expansion fails on each side. The assertion about a finite first derivative, with unrestricted \(o(h)\) remainder, remains open for \(F\).

## Two-prime step

Write \(r_m=\varphi(m)/m\) for squarefree \(m\). Begin with \(r_m>x\), \(q=r_m/(r_m-x)\) sufficiently large, and all primes in \(m\) smaller than \(q\). To obtain such a seed, take the product of successive Euler factors starting above any fixed large threshold. Stop just before the first product at or below \(x\). This occurs since the Euler product tends to zero, and the omitted crossing prime is at most \(q\).

Suppose \(\vartheta<1\) and the band \(q+q^\vartheta\le p_1\le q+Cq^\vartheta\) has \(\gg q^\vartheta/\log q\) primes. Set \(U=q^\vartheta\), \(b=2-\vartheta\), \(Y=q^b\) and \(\delta=\vartheta/b\), so \(U=Y^\delta\). For \(u=p_1-q\), direct division gives the next parameter

\[
q'=\frac{q(p_1-1)}{p_1-q}=q+\frac{q(q-1)}{u}\asymp Y .
\]

Its derivative with respect to \(u\) has absolute value \(\asymp Y/U\) on the band. Distinct \(p_1\)'s therefore give \(q'\)'s separated by at least \(cY/U\).

Let \(d_n=p_{n+1}-p_n\), and suppose \(\sum_{p_n\le X}d_n^2\ll_\epsilon X^{T+\epsilon}\). Choose \(0<\gamma<1\) with

\[
\gamma>\max\bigl(T-1,(T-\delta)/2\bigr).
\]

Exclude each \(q'\) in a **closed** prime gap of length larger than \(Y^\gamma\). Each excluded gap of length \(d_n\) contains at most \(1+O(d_nU/Y)\) candidates. Gaps meeting the candidate range have lower endpoint \(O(Y)\). Consequently the number excluded is

\[
\ll_\epsilon Y^{T+\epsilon-2\gamma}
   +(U/Y)Y^{T+\epsilon-\gamma}
   =o(U/\log q).
\]

Some \(q'\) survives, with strictly preceding and strictly following primes \(p_2^-,p_2^+\) each within \(Y^\gamma\). When \(q'\) is prime the use of closed gaps covers its two neighboring gaps. These primes exceed \(p_1\), since \(q'\asymp Y\) and \(Y/q\to\infty\). The endpoint \(r^\pm=r_{mp_1p_2^\pm}\) lies strictly on the indicated side of \(x\). Its absolute inverse parameter satisfies

\[
Q^\pm=\frac{r^\pm}{|r^\pm-x|}
      =\frac{q'(p_2^\pm-1)}{|p_2^\pm-q'|}
      \gg Y^{2-\gamma}=q^{a},\qquad a=b(2-\gamma).
\]

The two new factors satisfy \(p_1p_2^\pm\ll q^{1+b}\). The upper endpoint is again eligible, since \(Q^+\gg Y^{2-\gamma}\gg p_2^+\). Iterate only this upper endpoint. At every stage the alternative lower endpoint supplies a left-side approximation.

## Denominator and cylinder estimates

Set \(z_j=\log q_j\), where \(q_j\) is the parameter on the iterated upper branch, and \(w_j=\log m_j\). The preceding estimates give \(z_{j+1}\ge a z_j-O(1)\), \(w_{j+1}\le w_j+(1+b)z_j+O(1)\). Take \(a>1\) and start sufficiently large. Then \(j=O(\log z_j)\). With \(k=(1+b)/(a-1)\), subtraction shows \(w_{j+1}-kz_{j+1}\le w_j-kz_j+O(1)\). Applying this also to the final lower choice gives, on both sides,

\[
m\le Q^{k}(\log Q)^{O(1)},\qquad
\omega(m)=O(\log\log Q),\qquad
|r_m-x|\asymp_x Q^{-1}.
\]

For fixed \(M>\max(1,\beta)\), prescribe the exact prime pattern through \(P=Q^{M+1}\), which exceeds every factor of \(m\). Its probability is

\[
\frac{s^{\omega(m)}}{\varphi(m)}
\prod_{p\le P}\left(1+\frac{s}{p-1}\right)^{-1}
\gg_s \frac{1}{m(\log Q)^{O_s(1)}} .
\]

The omitted ratio loss has conditional expectation \(O_s(P^{-1})\), since it is at most \(\sum_{p>P}B_p/p\) and the omitted marks are independent. Thus at least half the prescribed mass lies in \((r_m-Q^{-M},r_m]\) for large \(Q\). Both endpoints stay on the same side of \(x\), and both distances are \(\asymp_x Q^{-1}\). A one-sided affine expansion with error \(O(h^\beta)\) would bound this interval's mass by \(O_\ell(Q^{-M})+O(Q^{-\beta})\), by subtraction at its endpoints. The lower bound \(Q^{-k}(\log Q)^{-O_s(1)}\) contradicts this when \(\beta>k\).

## Constants and references

The proposed parameters \(\vartheta=4/7,T=5/4,\gamma=3/7\) are valid. The exceptional exponents are \(11/28<2/5\) and \(2/5-1+5/4-3/7<2/5\). Then \(a=110/49\) and \(k=119/61\). Guth–Maynard's short-interval prime asymptotic supplies the first band since \(4/7>17/30\). The square-moment bound is due to Peck. Maynard's preprint records the same result and acknowledges the earlier proof. [Guth and Maynard](https://doi.org/10.4007/annals.2026.203.2.6) · [Maynard, *On the difference between consecutive primes*](https://arxiv.org/abs/1201.1787)

Baker, Harman and Pintz's final displayed inequality on p. 562 gives \(\pi(z+z^{0.525})-\pi(z)\ge (9/100)z^{0.525}/\log z\) for sufficiently large \(z\). Taking \(z=q+q^{21/40}\) and \(C=3\) suffices, including harmless integer rounding. Stadlmann's Theorem 1 supplies \(T=123/100\). Thus \(\vartheta=21/40,\ b=59/40,\ \delta=21/59\). Here \((T-\delta)/2>T-1\), and one can take \(\gamma\) arbitrarily close to \((T-\delta)/2\) from above. Since \(b(2-(T-\delta)/2)-1=b(3-T)/2\), the infimum of \(k\) is \(2(1+1/b)/(3-T)=6600/3481\). Choose \(\gamma\) separately for each \(\beta\) strictly above this value. [Baker, Harman and Pintz, *The difference between consecutive primes, II*](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf) · [Stadlmann, *On the mean square gap between primes*](https://arxiv.org/abs/2212.10867)

For the totient distribution, Toulmonde studied lower bounds on interval increments and errors in approximating increments at attained ratios. The available abstract does not identify an arbitrary-centre affine-contact exponent. A historical priority claim requires fuller comparison. [Toulmonde, *Sur les variations de la fonction de répartition de \(\varphi(n)/n\)*](https://doi.org/10.1016/j.jnt.2005.10.015)
