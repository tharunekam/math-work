# Recovering the endpoint ruler from the integer mean

The open child `Erdos1191.erdos_1191.parts.i.R2.H1.R3.H1.R1.H2` concerns the integer code in parent blob `29828f3ec6d5b1f61ec23e292d7789cc0b8d5a7f`. Its consistency rule forces the cell at the difference of any two ordered endpoints to contain the smaller endpoint. Write \(E\) for all endpoints of positive-index positive cells, \(F(u)=|E\cap[1,u]|\), and

\[
 S(N)=\sum_{1\le i\le N}\lfloor\sqrt{N/b(i)}\rfloor,
\]

with the natural-number zero-denominator convention from the parent. Every positive difference of two marks has a unique smaller endpoint, since this is exactly the value of that cell. Thus the prefix marks form a Sidon ruler. Conversely, every nonzero contributing cell gives its two marks. These facts give an exact weighted pair formula.

## The finite triangle and rectangle

Put \(w_N(x)=\lfloor\sqrt{N/x}\rfloor\) for positive \(x\), and \(W_N(L)=\sum_{x\in E,\ x\le L}w_N(x)\). Then

\[
 S(N)=\sum_{x\in E,\ x\le N}w_N(x)\big(F(N+x)-F(x)\big),\qquad
 (F(N)-1)W_N(N)\le 2S(N)\le 2F(2N)W_N(N). \tag{1}
\]

The lower inequality holds because all pairs \(x<y\le N\) are counted at label \(y-x\), and a pair pays the heavier of \(w_N(x),w_N(y)\). Twice its weight is at least their sum. Summing over unordered pairs counts each marked weight exactly \(F(N)-1\) times. The upper inequality counts all possible later marks through \(2N\). These arguments include the empty ruler and use no limiting estimate.

If \(0\le L\le N\), put \(D_L=\lfloor(1+\sqrt{1+8L})/2\rfloor\). Any interval of length at most \(L\) contains at most \(D_L\) marks, since all pairwise positive differences are distinct integers at most \(L\). For \(x\le L\), both \(F(x)\) and \(F(N+x)-F(N)\) lie in \([0,D_L]\), hence \(|F(N+x)-F(x)-F(N)|\le D_L\). For \(L<x\le N\) the same absolute difference is bounded by \(F(2N)\). In particular,

\[
 |S(N)-F(N)W_N(N)|\le D_L W_N(L)+F(2N)\big(W_N(N)-W_N(L)\big). \tag{2}
\]

## Finite inverse bounds on dyadic counts

For \(k\ge0\), let \(C_k=F(4^k)\), \(C_{-1}=0\), \(a_k=C_k/2^k\), \(H_k=\sum_{j=0}^ka_j\), and \(T_k=\sum_{j=0}^k(C_j-C_{j-1})/2^j\). Telescoping gives \(H_k=2T_k-a_k\), so \(T_k\le H_k\le2T_k\). For a mark \(x\le4^k\), put \(w=\lfloor\sqrt{4^k/x}\rfloor\). Its contribution to \(2^kH_k\) is

\[
 \sum_{t=0}^k 2^t\mathbf1_{x\le4^{k-t}}
 =\sum_{t=0}^k 2^t\mathbf1_{2^t\le w}.
\]

This is the sum of all positive powers of two up to \(w\), including \(2^0\). It equals \(2^{\lfloor\log_2 w\rfloor+1}-1\) when \(w>0\), giving the pointwise bounds \(w\le\text{contribution}\le 2w\). Consequently

\[
 \tfrac12 H_k\le W_{4^k}(4^k)/2^k\le H_k. \tag{3}
\]

Suppose \(N/m\le S(N)\le MN\) for all sufficiently large integer \(N\), with positive \(m,M\). There must eventually be at least two marks, since otherwise all means vanish. At any \(k\) with \(4^{k-1}\) in this range and \(C_k\ge2\), (1) at horizons \(4^{k-1},4^k\) and (3) imply

\[
 \ell:=1/(2m)\ \le a_kH_k \le\ 8M=:h. \tag{4}
\]

The lower bound uses \(F(2\cdot4^{k-1})\le C_k\). For the upper bound use \(C_k\le2(C_k-1)\). If (4) holds for indices \(K+1,\ldots,k\), then

\[
 H_K^2+(k-K)\ell\le H_k^2\le H_K^2+2(k-K)h,
\]

since \(H_j^2-H_{j-1}^2=a_j(H_j+H_{j-1})\). At \(k>K\) this also yields

\[
 \frac{\ell^2}{H_K^2+2(k-K)h}\le a_k^2\le
 \frac{h^2}{H_K^2+(k-K)\ell}.
\]

In particular \(F(x)\asymp\sqrt{x/\log x}\) at every sufficiently large real \(x\), by monotonicity between consecutive powers of four. The constants and the initial range may depend on the mean bounds. Together with the forward implication in the sibling H1, this recovers the critical-order obstruction to H2.

## An unconditional dyadic obstruction

Let \(Q_k=\sum_{j=0}^kS(4^j)/4^j\). Every consistent code satisfies

\[
 H_k^2/8-2\ \le Q_k \le H_{k+1}^2.\tag{7}
\]

For the lower bound, (1) and (3) give \(4S(4^j)/4^j\ge(a_j-2^{-j})H_j\) if \(C_j\ge1\); it is also true for \(C_j=0\). With \(H_{-1}=0\), summing \(2a_jH_j\ge H_j^2-H_{j-1}^2\) gives \(\sum_{j\le k}a_jH_j\ge H_k^2/2\). Sidon interval capacity gives \(C_j(C_j-1)\le2\cdot4^j\), so \(C_j\le2\cdot2^j\) and \(H_j\le2(j+1)\). The accumulated diagonal error is at most \(\sum_{j\le k}2^{-j}H_j\le2\sum_{j\ge0}(j+1)2^{-j}=8\). This proves the left inequality. The other side follows from \(S(4^j)/4^j\le2a_{j+1}H_j\le H_{j+1}^2-H_j^2\).

If \(\liminf H_k^2/k=0\), a subsequence of \(Q_{k-1}/k\) tends to zero, forcing arbitrarily small normalized means at arbitrarily late geometric horizons. If \(\limsup H_k^2/k=\infty\), then \(Q_k/k\) is unbounded and the normalized means have unbounded limsup. Either test proves the H2 dichotomy for the corresponding subclass of codes. These tests make no advance assumption that the means already lie in a bounded positive band.

## Recovering the asymptotic mean and the count

Write \(R(x)=\sum_{v\in E,\ v\le x}v^{-1/2}\). For \(t\ge1\), summation by parts gives

\[
 R(t)=F(t)/\sqrt{t}+U(t),\qquad U(t)=\tfrac12\int_1^t F(u)u^{-3/2}\,du.
\]

At a positive bounded mean, the bounds just proved imply \(R(t)\asymp\sqrt{\log t}\). Choose \(L=\lfloor N/(\log N)^3\rfloor\). There are \(O(\log\log N)\) dyadic shells between \(L\) and \(N\), each carrying reciprocal-root mass \(O(1/\sqrt{\log N})\) by the upper count bound. The omitted floors in \(W_N(N)\) produce at most \(F(N)\) total error. Applying (2) gives the uniform estimate

\[
 S(N)=\sqrt N F(N)R(N)+ O\!\left(\frac{N\log\log N}{\log N}\right). \tag{5}
\]

Indeed \(D_LW_N(L)\ll\sqrt L\sqrt N\sqrt{\log N}\ll N/\log N\). The second term in (2) is at most \(F(2N)\sqrt N\big(R(N)-R(L)\big)\ll N\log\log N/\log N\). Replacing \(W_N(N)\) by \(\sqrt N R(N)\) costs at most \(F(N)^2\ll N/\log N\).

These estimates give an inverse formula even when \(S(N)/N\) oscillates between positive constants. Let \(B(N)=\sum_{1\le j\le N} S(j)/j^2\), so \(B(N)\asymp\log N\), and let \(a(t)=F(t)/\sqrt t\). Almost everywhere, \((U^2)'=a(t)U(t)/t\). Equation (5), the identity \(R=U+a\), and \(a^2=O(1/\log t)\) show that

\[
 U(N)^2=B(N)+O\big((\log\log N)^2\big).
\]

For clarity, extend the normalized sequence \(S(j)/j\) constantly on \([j,j+1)\). The corresponding \(a(t)R(t)\) differs from \(a(j)R(j)\) by \(O(1/j)\) there. The logarithmic integral of the piecewise-constant sequence \(S(j)/j\) differs from the discrete \(B(N)\) by a bounded quantity, since \(\log(1+1/j)=j^{-1}+O(j^{-2})\). Integrating the error \(O(\log\log t/(t\log t))\) in (5) costs \(O((\log\log N)^2)\). As \(a(N)/U(N)=O(1/\log N)\), this proves

\[
 \boxed{F(N)=\frac{S(N)}{\sqrt{N B(N)}}
 \left(1+O\!\left(\frac{(\log\log N)^2}{\log N}\right)\right).} \tag{6}
\]

In particular, for \(\mu>0\), \(S(N)/N\to\mu\) if and only if \(F(N)\sim\sqrt{\mu N/\log N}\). For the forward direction use \(B(N)\sim\mu\log N\) in (6). For the reverse direction the assumed asymptotic of \(F\) directly gives \(R(N)\sim\sqrt{\mu\log N}\) by summation by parts. The proof of (5) used only \(F(t)\asymp\sqrt{t/\log t}\), so it applies in this direction as well. All logarithms are natural.

The exact count recovery is a restriction on any proposed counterexample. The remaining existence question is whether a Sidon ruler can realize the two-sided critical-order profile. No root theorem or new upstream submission is claimed here.
