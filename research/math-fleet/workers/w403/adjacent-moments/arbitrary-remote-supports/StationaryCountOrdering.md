# Ordering moving and stationary cardinalities

Write \(W_d(S)=\sum_{I\subseteq S}(d)_{|I|}\prod_{i\in I}2^i\) for finite sets of positive exponents. In a positive affine family of equal ordinary and exceptional moments with registered odd counts, use the [known terminal orders](MovingOrderBand.md) \(K=2^A,\ Q=K+g,\ 16\le K,\ g<K\). Write \(t,v\) for the stationary counts at the smaller and larger terminal orders. Both counts are even. The prior gap result allows \(g=2\) or \(g\ge20\) even. Then:

* For \(g\ge20\), the smaller-terminal side has **at least \(g+2\) more stationary marks**: \(t-v\ge g+2\). Both stationary sizes are \(\gg_g K^{3/(g+4)}\). With smaller ordinary side the exponent improves to \(3/g\).
* For \(g=2\) with smaller exceptional side, \(t-v\ge4\) and both stationary sizes are \(\gg\sqrt K\).
* For \(g=2\) with smaller ordinary side, \(t-v\le-2\) and both stationary sizes are \(\gg K^{3/4}\).

In particular the exceptional stationary set is always strictly larger at gap two. None of these statements bounds heights or speed multiplicities. They concern affine families in @kamijyojapan's registered problem, whose isolated cases and unrestricted residuals are still open.

## Gaps at least twenty

Use the normalized ratio from [StationaryCountGrowth.md](StationaryCountGrowth.md):
\[
 e^{-2}<T=K\,2^V\frac{a!}{b!}\frac{(v+b)!}{(t+a)!}
      \frac{(K+t-1)!}{(K+g+v-1)!}<e^2,
 \qquad V=\nu_2((g-1)!),\quad\{a,b\}=\{0,2\}.
\]
Here \(a=0\) when the smaller side is ordinary and \(a=2\) otherwise. Let \(r=t-v\), even. If \(r\le b-a\), the stationary quotient has \(\ell=b-a-r\) factors in its numerator. Each \(t+a+i\), \(1\le i\le\ell\), is less than the corresponding \(K+t+i-1\) in the denominator of the other quotient. At least \(g+a-b\) further factors of size at least \(K\) remain there. Hence \(T\le2^g/K^{g-3}<1/8\).

If \(b-a<r\le g-2\), the reciprocal stationary quotient contains \(u=r+a-b>0\) factors and is at least \(u!\). Therefore
\[
 T\le\frac{2^g}{u!\,K^{g-r-1}}\le\frac{2^g}{(g-4)!\,K}<1/8 .
\]
For \(u<g-4\), each of the missing factors to reach \((g-4)!\) is below \(K\), and there are at most \(g-r-2\) of them. The last bound holds at \(g=20\) and decreases thereafter. Both cases contradict \(e^{-2}>1/8\). Thus \(r\ge g\). When \(r=g\), the total ordinary size equals the total exceptional size plus two in either orientation: the moving difference is \(2-g\) for smaller ordinary and \(g+2\) for smaller exceptional. @YizhiJiao's canonical theorem excludes exactly this equality. [Pinned predecessor, theorem `no_equal_prime_factor_count_collision`](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R2.lean)

Set \(N=\max(2,t+a,v+b)\). For \(r\ge g+2\), the quotient gives \(K^{r-g+1}<2e^2 N^{r+a-b}\). The exponent \((r-g+1)/(r+a-b)\) is smallest at \(r=g+2\). The earlier two-sided cardinality comparison transfers these lower bounds to each stationary size.

## Gap two and smaller exceptional side

Here \(a=2,b=0\), and \(t,v\ge2\) since both stationary sets contain exponent \(A-1\) by [order localization](StationaryOrderLocalization.md). If \(r=0\) then \(T=2K/[(t+1)(t+2)(K+t)(K+t+1)]<2/K\). If \(r\le-2\), matching all \(v-t-2\) small numerator factors with larger denominator factors leaves four denominators of size at least \(K\), so \(T\le2/K^3\). Both contradict \(e^{-2}\). The case \(r=2\) is the same canonical total-count exclusion. Thus \(r\ge4\) and \(K^{r-1}<2e^2N^{r+2}\) gives the claimed square-root lower bound.

## Gap two and smaller ordinary side

Here \(a=0,b=2\). For \(r=2\), \(T=K/2\). For \(r>2\), each of the \(r-2\) large numerator factors dominates its corresponding stationary denominator factor, so \(T>K/2\). Both are impossible since \(K/2\ge8>e^2\).

Suppose \(t=v=m\ge2\). By the common least exponent \(A-1\), the ordinary and exceptional sums \(u_C,u_B\) of reciprocal weights are in \([2/K,4/K)\). Define \(Y_C=A_K(C)/A_1(C)\) and \(Y_B=A_{K+2}(B)/A_3(B)\) with the positive normalized moments of [the order-64 count proof](Order64Exceptional.md). Then
\[
 T=\frac{K(m+1)(m+2)}{2(K+m)(K+m+1)}=\frac{Y_B}{Y_C},
 \qquad
 1-\frac4{K(m+2)}\le T\le\frac1{1-4/(Km)} .
\]
These bounds imply \(m<4\sqrt K\). Otherwise \(T\ge8/(1+4/\sqrt K+1/K)^2>8/7\), but its upper bound is at most \(8/7\). For \(4\le A<20\) direct integer enumeration finds no even \(m\) in this range meeting both inequalities.

For \(K\ge2^{20}\) we have \(\sqrt K<m<2\sqrt K\). If \(m\le\sqrt K\), \(T\le(1+2/\sqrt K)^2/2<0.51\); if \(m\ge2\sqrt K\), \(T\ge2/(1+2/\sqrt K+1/K)^2>1.98\). Both contradict the preceding interval. Let \(n=m\) on \(C\) and \(n=m+2\) on \(B\). The complementary-moment expansion gives \(1+u/n\le A_d\le1/(1-u/n)\). The top normalized moment differs from one by at most \(4/(K^2-4)\). Thus on each side
\[
 0\le Y-(1-u/n)\le (u/n)^2+4/(K^2-4) < 5/K^2 .
\]
In particular
\[
 |T-1|\le\frac{2+8/(m+2)+5m/K}{1-4/(Km)}\frac1{Km}
       <\frac{2.1}{Km},
\]
because \(|u_C-u_B|\le 2/K\). For the integer \(D=m(m-1)-2K\) this gives
\[
 |K D-2m(m+1)|=2(K+m)(K+m+1)|T-1|<4.3K/m .
\]
First \(0<D<9\) by \(\sqrt K<m<2\sqrt K\). Substituting \(m^2=2K+m+D\) back gives
\(\lvert D-4\rvert\le4.3/m+(4m+2D)/K<1\), so \(D=4\). But now \(K D-2m(m+1)=-4m-8\), contradicting \(4m^2+8m<4.3K\) because \(m^2>2K\). This excludes equal stationary counts at all orders. With \(r\le-2\), the other direction of the normalized inequality gives \(K^{1-r}<8e^2N^{2-r}\). The ratio \((1-r)/(2-r)\) is at least \(3/4\), as claimed.

[Exact integer audit](verify-stationary-ordering.cjs) · [Independent rational audit](verify-stationary-ordering.py) · [Results](stationary-ordering-check.json)
