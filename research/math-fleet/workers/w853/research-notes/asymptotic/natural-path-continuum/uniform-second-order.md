# Uniform second-order remainder for a centered permanent

Let \(0<\beta<1\) and \(d>0\) be fixed. For each \(n\), let \(B\) be real symmetric, \(B\mathbf1=0\), and suppose there is a real symmetric \(G\) such that
\[
 G\mathbf1=0,\qquad G+B,\ G-B\succeq0,\qquad
 \operatorname{tr}G^2\le\beta^2,\qquad \max_iG_{ii}\le d/n .
\]
In particular \(G\succeq0,\ \|G\|\le\beta,\ \operatorname{tr}G\le d,\ \|B\|\le\beta\). Put \(J=\mathbf1\mathbf1^T/n,\ H=\operatorname{per}(J-B)/(n!/n^n)\), and
\[
 F=\det(I-B^2)^{-1/2},\qquad E=B^2(I-B^2)^{-1},\qquad
 R=B(I-B^2)^{-1},\qquad e=\operatorname{diag}E .
\]
Then, uniformly over all such matrices,
\[
 \frac H F=1+
 \frac{\operatorname{tr}E^2+(\operatorname{tr}E)^2/2+\operatorname{tr}E/2}{n}
 -\frac32\sum_i e_i^2-e^T(E+R)e
 -\frac23\sum_{ij}\big(E_{ij}^3+R_{ij}^3\big)
 +O_{\beta,d}(n^{-2}) .
\]
Here \(\operatorname{tr}E^2=\operatorname{tr}(E^2)\) and scalar entries are cubed in the double sum. No rate of convergence of the spectra is assumed. A natural positive-semidefinite centered \(B\) with diagonal \(1/n\) admits \(G=B,d=1\). General perturbations require the stated centered majorant and a fixed strict bound on its Frobenius norm. This uniform theorem does not supply an explicit small-order comparison constant.

## Exact terms through first order

Use joint analytic and antiholomorphic Wick coordinates with cross-Gram \(B\) and both auto-Grams \(G\). Such a joint Gram is positive because the orthogonal sum/difference transformation gives \(G\pm B\). Either coordinate sum is zero. At order \(k\), the exact permanent expansion is \((-1)^k A_k {\cal W}(e_k(U)e_k(V))\) with \(A_k=n^k/(n)_k\). The finite Wick realization in 658a26fa1086e1a2f3acccf8abcb09ea4d877d19 suffices.

For the pair, quartic and cubic terms, use the companion signed-cross-resolvent.md. The singular pair contribution has generating function \(D(z)=\det(I-zB^2)^{-1/2}\), with \(z^m\) for physical degree \(2m\). The two even corrections together, evaluated without \(A_k\) at \(z=1\), contribute
\[
 -F\left(\tfrac32\sum_i e_i^2+e^TEe+\tfrac23\sum_{ij}E_{ij}^3\right).
\]
The retained odd correction, with its negative permanent sign and its two factors \(1/3\), is
\[
 -F\left(e^TR e+\tfrac23\sum_{ij}R_{ij}^3\right).
\]
The sums converge by the spectral gap or by the norm bounds below. The first-order contribution of \(A_k\) on the pair sequence is
\[
 \frac1{2n}[(2z\partial_z)(2z\partial_z-1)D(z)]_{z=1}
 =\frac F n\bigl[\operatorname{tr}E^2+(\operatorname{tr}E)^2/2+\operatorname{tr}E/2\bigr].
\]
This follows by differentiating \(\log D\). Here and below the pure-pair term, and the four marked terms in the companion, are the only series extended without their finite falling-factor weights.

## Uniformity over the degrees

Let \(v=\sqrt{d/n}\). For either auto-family,
\[
 \|p_j\|/\sqrt{j!}\ \le\beta v^{j-2}\quad(j\ge2)
\]
by the entrywise PSD bound \(|G_{ij}|\le d/n\) and the sum \(\sum G_{ij}^2\le\beta^2\). Use \(b_j=\beta v^{j-2}\) in the unsigned Newton expansion and \(p_m=\beta^m/(2^m m!)\) for its all-pair coefficient. Note \(\sqrt{(2m)!}p_m\le\beta^m\) from \(\binom{2m}{m}\le4^m\).

For a partition of \(2m\) into parts \(\ge2\), let \(h=m-\#\mathrm{parts}\) and let \(t\) be its number of nonpairs. Then \(t\le2h,\ \sum_{j\ge3}(j-2)\alpha_j=2h,\ \alpha_2=m-h-t\). Its unsigned coefficient divided by \(p_m\) is
\[
 (v^2/\beta)^h\,2^{h+t}\frac{m!}{(m-h-t)!}
    \prod_{j\ge3}\frac1{j^{\alpha_j}\alpha_j!}.
\]
For \(h\ge1\), there are at most \(2^{2h}\) possible nonpair profiles, by mapping them into the compositions of \(2h\). With \(m\ge1\), the total at that defect is therefore at most
\[
 p_m\,a_m^h,\qquad a_m=32d m^3/(\beta n).
\]
Defect \(0\) consists of the pure pair. Defect \(1\) consists exactly of a quartic or two cubics with the other blocks paired. Whenever \(a_m\le1/2\), the nonpair scalar remainder has size at most \(2p_m a_m\); after removing defect \(1\), it is at most \(2p_m a_m^2\). Consequently the exact even-term error after retaining the pure pair and the two left/right single-defect crosses is at most \(8\beta^{2m}a_m^2\). This uses one Cauchy–Schwarz term for the deviations on both sides and two terms involving a pure pair against defect \(\ge2\).

For \(2m+1\), \(m\ge1\), take \(h=m-\#\mathrm{parts}\). Now \(\sum(j-2)\alpha_j=2h+1,\ t\le2h+1\), the number of profiles is at most \(2^{2h}\), and the same calculation gives total at defect \(h\) at most \(2v m\,p_m a_m^h\). At \(h=0\) there is one cubic and \(m-1\) pairs. After removing it the scalar remainder is at most \(4vm\,p_m a_m\) when \(a_m\le1/2\). Hence the error in retaining just the one-cubic/side cross is bounded by a constant times \((2m+1)\beta^{2m}v^2 m^2 a_m\). The two even/odd error sums are bounded by \(C_{\beta,d}n^{-2}\), since \(\sum_m(m+1)^7\beta^{2m}<\infty\). Terms \(k=0,1\) directly give \(1,0\).

Choose a fixed \(s>1\) with \(s\beta<1\), and then a constant \(L=L_{\beta}\) sufficiently large. For physical degrees \(k\le L\log n\), \(a_m\le1/2,\ A_k\le2\) for all sufficiently large \(n\). For these degrees,
\[
 A_k=1+\frac{k(k-1)}{2n}+O((k+1)^4/n^2)
\]
uniformly, from \(-\sum_{j<k}\log(1-j/n)\) and the exponential Taylor remainder. The error from this expansion in the pure-pair sum is \(O_{\beta}(n^{-2})\). Each explicitly retained marked even/odd term has size bounded by \(C_{\beta,d}n^{-1}(m+1)^4\beta^{2m}\), by its scalar partition bound. Thus replacing \(A_k\) by one on those terms costs \(O_{\beta,d}(n^{-2})\). These bounds for the *fixed partition classes* hold without \(a_m\le1/2\), since they use only \(h=0,1\), so their unweighted tails beyond \(L\log n\), and those of the retained pair and its first derivative correction, are \(O_{\beta,d}(n^{-2})\) on increasing \(L\).

For the actual high degrees, finite coefficient extraction and AM–GM for zero-sum coordinates give
\[
 A_k|{\cal W}(e_k(U)e_k(V))|\le7\sqrt{k}\,h_k(G).
\]
The factor \(7\sqrt k\) follows from the binomial mode bound in e6919c45f47b2e1bc52f66fe9d24eeb1209f65e1; Cauchy–Schwarz applies to the two centered auto-families, which have the same Gram. With eigenvalues of \(G\) in \([0,\beta]\) and \(\operatorname{tr}G\le d\), convexity gives \(\sum s^k h_k(G)\le(1-s\beta)^{-d/\beta}\). The weighted actual tail above \(L\log n\) is \(O_{\beta,d}(n^{-2})\) by the same sufficiently large fixed \(L\). This handles every degree through \(n\) without bounding the falling-factor-weighted marked series beyond its natural range. Since \(F\ge1\), division preserves the uniform error. These arguments also bound every displayed correction by \(O_{\beta,d}(1/n)\).

## An actual stochastic sign test

Take \(n\) divisible by \(3\), and normalize repetitions of \((-1,-1,2)\) to a unit vector \(w\). For \(B=\lambda ww^T,\ \lambda=\pm8/17\), \(S=J-B\) has strictly positive entries and is doubly stochastic. Here \(F=17/15\), \(n\sum w_i^4=3/2,\ n(\sum w_i^3)^2=1/2\). Substitution gives
\[
 \lim n(H/F-1)=-1952/54675\quad(\lambda=8/17),\qquad
 \lim n(H/F-1)=1504/9375\quad(\lambda=-8/17).
\]
For exact finite controls the program expands \(\prod_i(1+t\,a_i)\) for the unnormalized integer entries \(a_i\). With its coefficients \(c_k\) and \(T=\sum a_i^2\),
\[
 H=\sum_{k=0}^n(-\lambda)^k A_k k!c_k^2/T^k .
\]
The program uses this rational identity at thirty parameter/order combinations through \(n=384\). In the two strictly positive example sequences \(n(H/F-1)\) at \(384\) is approximately \(-.035961261\) and \(+.161212759\). Therefore even positivity of the stochastic matrix does not order its permanent on a fixed side of the uncorrected determinant. The uniform theorem itself is asymptotic; these examples do not decide a W853 cutoff or equality at any finite missing order.

## Relation to the literature

Peter McCullagh, “An asymptotic approximation for the permanent of a doubly stochastic matrix,” *Journal of Statistical Computation and Simulation* 84 (2014), 404–414, proves the leading determinantal approximation with an order (1/n) relative error for moderate-deviation sequences. Section 4.3 displays first-correction terms through degree six. The formula above jointly sums the first correction over all degrees under the specified centered-majorant assumptions and bounds the remaining terms uniformly. No priority claim is needed for that application. [DOI](https://doi.org/10.1080/00949655.2012.712122) · [Author’s paper](https://www.stat.uchicago.edu/~pmcc/reports/per_approx.pdf)
