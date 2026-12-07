# Dispersion of signed totient errors at every fixed prime cutoff

Fix a reduced rational \(x=A/D\in(0,1)\), \(t>0\), a bounded interval \(I\) of positive length, and \(B>0\). Write \(M=\prod_{p\le H^t}p^{B_p}\) for independent bits of means \(1/p\), \(R_m=\varphi(m)/m,\ e_m=D\varphi(m)-Am\), and \(E_H=\{H(R_M-x)\in I\}\). There are fixed cutoffs separating a designated group of upper primes, and constants \(C,C',c>0\), such that the following holds. Let \(n\) be the product after deleting the designated upper primes. For *any* prescribed lists \({\cal L}_H(n)\subset\mathbb Z\), with \(\# {\cal L}_H(n)\le H^B\),
\[
 \Pr(E_H,\ e_M\notin{\cal L}_H(n),\ M\le H^{C'})\ \ge\
        \frac{c}{H(\log H)^C}                                             \tag{1}
\]
for every sufficiently large \(H\). Both signs are allowed by choosing \(I\). Even a list chosen using the entire lower product can be avoided with this mass.

## Exact reconstruction from an integer error

Write the selected product as \(nL\) with disjoint prime factors. Suppose \(W\mid n\), \(\gcd(W,D\varphi(n))=1\), and \(L<W\). Then the integer \(e_{nL}\), together with \(n\) and a specified \(W\) satisfying these conditions, determines \(L\) uniquely. Indeed
\[
 e_{nL}\equiv D\varphi(n)\varphi(L)\pmod W,\qquad 0<\varphi(L)<W.
\]
This gives \(\varphi(L)\) itself. The exact identity \(AnL=D\varphi(n)\varphi(L)-e_{nL}\) gives \(L\). No bound on \(n\), multiplicity result for totients, or sign restriction on the error is used.

## Proof of (1)

Choose \(0<u_*<u_0<u_1<\min(1,t)\), an integer \(k\) with \(ku_1>B+1\), and an integer \(\ell\) with \(\ell u_0>ku_1\). Select exactly \(\ell\) primes in \((H^{u_0},4H^{u_0}/3]\), with product \(W\), and \(k\) primes in \((H^{u_1},4H^{u_1}/3]\), with product \(L\). All other factors of \(M\) are in a further prefix \(z\) through \(H^{u_*}\); put \(n=zW\). Every lower-band prime \(r\mid W\) survives in the reduced denominator of \(R_n\): it exceeds every prime of \(z\), and \(r\mid s-1\) for a different prime in its own band would give \(s=r+1\), impossible for these odd primes. Also \(r\nmid D\) for large \(H\). Thus \(\gcd(W,D\varphi(n))=1\) and \(W>L\), uniformly for large \(H\).

For each fixed \(W,L\) set \(y=x/(R_WR_L)=x+o(1)\) uniformly, in a fixed compact subinterval of \((0,1)\). We use the following precise input of the [all-power interval theorem](all-power-cutoff-window-mass.md): for a fixed positive exponent \(u_*\), fixed fine interval \(J\) of positive length, and centre \(y\) in a fixed compact subinterval of \((0,1)\), the prefix through \(H^{u_*}\) has mass \(\gg H^{-1}(\log H)^{-C_0}\) on \(H(R_z-y)\in J,\ z\le H^{C_1}\), with \(C_0,C_1\) and the lower constant uniform in \(y\). Choose a fixed \(J\) compactly inside \(I\), so \(R_WR_LJ\subset I\) for large \(H\). Every one of these small-prefix hits gives \(E_H\).

The probability weight of \(zWL\) equals the small-prefix weight of \(z\) times
\[
 \frac{V(H^t)}{V(H^{u_*})}\prod_{p\mid WL}\frac1{p-1},
 \qquad V(P)=\prod_{p\le P}(1-1/p).
\]
The Mertens ratio tends to \(u_*/t\). The sum of the odds products for the prescribed packets is \(\gg(\log H)^{-k-\ell}\): each fixed-factor band contains \(\asymp H^{u_i}/\log H\) primes and the numbers of choices are the corresponding binomial coefficients. Decomposition is unique by the disjoint prime ranges. Consequently the specified family has mass \(\gg H^{-1}(\log H)^{-C}\) and \(zWL\le H^{C'}\).

For fixed \(n\) each listed error occurs for at most one upper packet, by reconstruction. The total listed mass is bounded by
\[
 \sum_n\frac{V(H^t)}{\varphi(n)}
       H^B\,O_k(H^{-ku_1})\ \ll_k H^{B-ku_1}.
\]
The sum of the prefix probabilities is at most one. Our strict choice of \(k\) makes this negligible compared with the family lower bound, proving (1).

## A cancellation estimate for broad exponent bands

For fixed \(c,t,\tau,\epsilon>0\), put
\[
 G_c(M)=\prod_{\substack{r\ge H^c,\ r\mid M\\r\mid\varphi(M)}}r.
\]
Then
\[
                 \Pr(G_c(M)>H^{\tau+\epsilon})
                  \ll H^{-\tau-\epsilon/2}.                              \tag{2}
\]
If the product exceeds the threshold, select distinct factors \(r\) until their product first exceeds \(H^{\tau+3\epsilon/4}\). At most \(1+(\tau+3\epsilon/4)/c\) factors are needed. For each \(r\) choose one distinct-from-\(r\) selected witness prime \(s\) with \(r\mid s-1\), which exists since \(M\) is squarefree. Witnesses may coincide with one another or with other sources. Draw the arrows \(r\to s\). Each source has one outgoing arrow, every arrow goes to a larger prime, and the number of vertices is bounded in terms of the fixed parameters.

Fix the labelled graph, order of its distinct vertices, and dyadic bins \([X_w,2X_w)\) of all vertices. Their joint selection probability for specified prime values is the product of the reciprocals. Sum assignments in descending order. When summing a vertex \(w\), the smaller sources \(r\) pointing to it are still fixed and pairwise distinct, and \(w\equiv1\pmod{R}\) for \(R=\prod_{r\to w}r\). Dropping other restrictions, the sum of \(1/w\) is at most \(O_t(\log H)/R\), since \(w=1+jR,\ j\ge1\). For no incoming arrow use \(R=1\). Replace this by \(O_t(\log H)\prod_{r\to w}X_r^{-1}\) immediately. This recorded factor is constant on the fixed bins and remains present when the smaller vertices are subsequently summed. Each source contributes its saving exactly once. The product of its dyadic lower bounds is at least \(2^{-O(1)}H^{\tau+3\epsilon/4}\). There are only finitely many graph patterns and a fixed power of \(\log H\) choices of bins. This proves (2), retaining distinctness of the unsummed lower variables at every step.

## Positive component under a derivative hypothesis

If \(F_X'(x)\) is finite and positive, then for every \(t,B\) one can choose *fixed exponent bands*, depending on \(t,B\), for the removable group so that
\[
 \liminf_{H\to\infty}H\Pr(E_H,\ e_M\notin{\cal L}_H(n))>0               \tag{3}
\]
uniformly in the parent-dependent lists. Here a bound \(M\le H^{C'}\) is not imposed. The entire prefix window is \(O_t(1/H)\) under this hypothesis: independently suppress primes between \(H^t\) and \(H^{t+2}\), at constant cost, and bound the post-\(H^{t+2}\) tail by \(1/H\) with probability tending to one; then apply the full local upper derivative.

Choose \(0<a_0<b_0<a_1<b_1<\min(t,1)\), \(b_0/a_0<1.1\), \(k a_1>B+1\), and \(\ell a_0>k b_1+1+\epsilon\) with \(\ell\) above the [high-factorial threshold](high-factorial-all-cutoff-tangents.md) for the lower band. The marked sector with exactly \(\ell\) lower-band primes, exactly \(k\) upper-band primes, and no other prime above \(H^{a_0}\) through \(H^t\), has mass \(\asymp H^{-1}\) on \(E_H\). In detail, apply that theorem in the full signed window to the lower rich sector together with all upper count and void constraints through \(H^{t+2}\). Their ordinary independent Poisson probability is strictly positive. The void on \((H^t,H^{t+2}]\) has independent probability tending to \(t/(t+2)\). The expected post-\(H^{t+2}\) ratio displacement is \(O(H^{-t-2}/\log H)\), so a fixed multiple of \(H^{-1}\) is exceeded with probability \(o(H^{-1})\). Contract and expand the signed interval before letting the endpoint margin decrease to zero. This gives the claimed prefix sector mass.

Remove the upper packet \(L\). By (2) with \(\tau=1,\ c=a_0\), outside an \(o(1/H)\) event the product of all cancelled lower primes in the original \(M\) is at most \(H^{1+\epsilon}\). Cancellation in \(n\) implies cancellation in \(M\), since \(\varphi(n)\mid\varphi(M)\). The product \(W\) of surviving lower primes in \(n\) therefore exceeds \(H^{\ell a_0-1-\epsilon}>H^{k b_1}\ge L\) for large \(H\), and is coprime to \(D\varphi(n)\). Conditional on \(n\), this \(W\) is specified independently of the candidate \(L\). Reconstruction and the same listed-mass bound \(O_k(H^{B-ka_1})\) as above prove (3).

The estimates give dispersion of distinct *integer numerators* and allow arbitrary lists chosen after the lower Euler factors have been revealed. They leave open whether the total signed window mass has a finite positive limiting slope at either \(3/4\) or \(5/8\).
