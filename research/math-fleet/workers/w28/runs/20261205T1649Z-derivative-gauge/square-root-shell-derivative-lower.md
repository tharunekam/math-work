# Necessary lower bound for an entire square-root shell chain

Work with \(Y=\sum_p B_p w(p)\), \(w(p)=\log(p/(p-1))\), where the independent marks have means \(1/p\), and \(X=\exp(-Y)\). Put \(H=1/h\). Suppose the CDF of \(Y\) has a finite positive two-sided derivative \(D\) at \(y\). For an interior ratio \(x=e^{-y}\) this is equivalent to a finite positive ratio derivative \(d\), with \(D=xd\). All statements below apply both to \(Y\) and to its prefix \(Y_H=\sum_{p\le H}B_pw(p)\).

Fix \(c>1\), a small fixed \(0<\epsilon<1/4\), and a bounded interval \(I\) of positive length. Set \(U_0=H,\ U_s=c\sqrt{U_{s-1}}\), and \(k=\max\{s:U_s\ge L_0\}\) for a sufficiently large fixed \(L_0>c^2\). Write \(D_s=[U_s,(1+\epsilon)U_s]\), \(M_s=[U_{s-1}^{.70},U_{s-1}^{.71}]\). These \(2k\) regions are disjoint once \(L_0\) is sufficiently large. If \(E\) requires the ordinate in \(y+I/H\), and exactly one marked prime in every one of the \(2k\) regions, then
\[
 \Pr(E)\ \ge\ {1\over H}\,C^{-k}\prod_{s=1}^k {1\over\log U_s}.                 \tag{1}
\]
Here \(C\ge1\) and the minimum admissible \(L_0\) may depend on the fixed data and the derivative centre, independently of \(H\). Consequently the same lower bound applies when only occupancy of the target shells \(D_s\) is required. A positive derivative at a ratio centre gives the analogue for \(X\in x+I/H\) by using a fixed closed subinterval of the corresponding log interval.

## Coarse mass despite all the deleted prime regions

Erase every bit in \(\mathcal A=\bigcup_s(D_s\cup M_s)\) and write \(Y'\) for the independent law on the others, with or without the prefix cutoff. All primes up to \(U/2\) remain, \(U=U_k\). For any fixed smooth compactly supported \(f\), uniformly over every such erasure,
\[
 \left|\mathbb E f(U(y-Y'))-\mathbb E f(U(y-Y))\right|
 \ll_{f,y}1/(U\log U).
\]
Indeed \(Z=Y_{\le U/2}\) satisfies \(\Pr(|Z-y|\le r)\ll_y r+1/U\) uniformly: independently suppress \(U/2<p\le U^2\) at constant cost by Mertens and restrict the later tail to \(\le1/U\) at constant cost by its first moment. The derivative gives a local upper bound for \(Y\), extended to large \(r\) by enlarging the constant. For \(Z+T\) with \(T\) any independent sub-tail beyond \(U/2\), Lipschitz continuity and support bound the difference of its test expectation from that for \(Z\) by a constant times \(\mathbb E[\min(UT,1)(T+1/U)]\le2\mathbb ET\ll1/(U\log U)\). Compare both laws to \(Z\). Thus every fixed compact interior subinterval \(J_U=y-[B,A]/U\), \(0<A<B\), has \(Y'\)-mass \(\gg1/U\) for all \(U\ge L_0\) with sufficiently large \(L_0\): use a nonzero smooth nonnegative minorant, and the assumed derivative for the full law. This uniform estimate is needed because the last scale may stay bounded as \(H\to\infty\).

## Positive prime kernels with uniform constants

Choose \(A=1/(1+3\epsilon/4)\), \(B=1/(1+\epsilon/4)\), and use the same \(J_Q=y-[B,A]/Q\) for every intermediate scale. At the starting scale \(P=H\) use a fixed closed interval of positive length inside \(y+I/H\) instead. In each \(M_s\) choose a disjoint cell \([V,(1+\epsilon)V]\) for a power of two \(V\), contained in that region. There are at least \(\kappa\log U_{s-1}\) choices once \(L_0\) is sufficiently large. Each pair of successive scales \((P,Q)\) in the alternating sequence \(H,V_1,U_1,V_2,U_2,\ldots,V_k,U_k\) has
\[
 30/43+\delta < {\log Q\over\log P}<1-\delta
\]
for an absolute fixed \(\delta>0\) and sufficiently large \(L_0\) depending also on \(c\). Indeed the ratios of the two kinds tend into \([.70,.71]\) and \([.5/.71,.5/.70]\), respectively.

For every \(z\in J_Q\), the real \(p\) with \(z+w(p)\in J_P\) form an interval of length \(\gg_{I,\epsilon} Q^2/P\) inside \([Q,(1+\epsilon)Q]\). To see containment, \(Qw(p)\) lies within \(O(Q/P)\) of \(Q(y-z)\in[A,B]\), and \(w^{-1}(t)=1/(1-e^{-t})=1/t+O(1)\). This gives a strict margin from both cell endpoints for \(Q\ge L_0\). The interval length follows by \(w'(p)=-1/[p(p-1)]\). The exponent margins give \(Q^2/P\ge Q^{17/30+\delta'}\) for some \(\delta'>0\). The prime number theorem in short intervals above exponent \(17/30\) (Guth and Maynard, *New large value estimates for Dirichlet polynomials*) gives, for every such \(z,P,Q\), the lower bound
\[
 \sum_{\substack{p\ \mathrm{prime}\\Q\le p\le(1+\epsilon)Q\\z+w(p)\in J_P}}
       {1\over p-1}\ \ge\ C_1^{-1}{Q\over P\log Q}.                    \tag{2}
\]
All constants are absolute once the fixed geometry is chosen. The use of a strict margin permits all scales \(Q\ge L_0\) under one threshold. No growing-depth convergence assertion for a point process is used.

## Entire chain

The exact probability of specified marks, exactly one per region, is the void factor \(\prod_{p\in\mathcal A}(1-1/p)\) times the unrestricted expectation over \(Y'\) of the sum over inserted prime tuples weighted by \(\prod(p-1)^{-1}\). Mertens gives a uniform positive lower bound per macro bridge, and also per target shell, so the void factor is at least \(C_2^{-k}\). For each tuple of chosen bridge cells start on \(J_{U_k}\). Apply (2), in reverse scale order, at every attainable ordinate. Positivity makes the lower bounds multiply. The scale ratios telescope to \(U_k/H\), cancelled at the bottom by the coarse-mass factor \(1/U_k\). Different bridge-cell tuples give disjoint possibilities for the inserted marks. There are \(\gg\log U_{s-1}\) choices of cell in \(M_s\), cancelling its factor \(1/\log V_s\) up to constants per step. This proves (1).

With \(t=\log\log H\), \(k=t/\log2+O_{c,L_0}(1)\) and \(\log U_s=2^{-s}\log(H/c^2)+2\log c\). Summing logarithms gives \(\sum_s\log\log U_s=t^2/(2\log2)+O_{c,L_0}(t)\); the sum of the corrections from \(2\log c\) is bounded by a geometric series read from the last scale. Under the derivative hypothesis the fine hit and all target occupancies therefore have probability at least
\[
 H^{-1}\exp[-t^2/(2\log2)-O(t)].
\]
For sufficiently narrow \(\epsilon\) the independent square-root deletion upper bound for the very same target occupancy event is \(O(H^{-1}\exp[-(2\log c/\log2)t])\). These bounds are compatible for every fixed \(c\). The leading quadratic logarithmic cost in the lower bound is also the cost of unconditioned occupancy of all narrow target shells: Mertens or the ordinary PNT gives each shell occupancy comparable to \(1/\log U_s\), independently. A fixed-width interval in log-exponent space has a positive limiting prime-odds mass; the multiplicative ranges in this result have exponent width \(O(1/\log U_s)\) and their occupancies have vanishing mass as \(U_s\to\infty\).

The companion note gives an exact fixed-depth asymptotic and a concrete inverse-prime test at the nonattained rational \(3/4\). Neither estimate determines the derivative there.
