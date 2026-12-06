# A fixed-power bound with any bounded number of primes above a polylogarithmic cutoff

Fix a nonattained rational \(x=a/b\in(0,1)\), \(A>0\), and a nonnegative integer \(J\). Put \(H=1/h\). In the ordinary squarefree Euler prefix with any cutoff \(Z\le H^B\), \(B>0\) fixed, write \(n=\prod_{p\le Z}p^{B_p}\), \(\Pr(B_p=1)=1/p\), and \(R_n=\varphi(n)/n\). There exists \(\delta=\delta(A,J)>0\) such that, for all fixed \(C,D>0\) and \(Y\le C(\log H)^A\),
\[
 \Pr\bigl(|R_n-x|\le D/H,\ \#\{p\mid n:p>Y\}\le J\bigr)
   \ll_{x,A,J,B,C,D} H^{-1/2-\delta}. \tag{1}
\]
The constants \(B,C,D\) do not enter the exponent. On a right-sided window \(0<R_n-x\le D/H\), the same proof applies to every rational interior centre, including attained ones.

For the primitive crossing antichain \(\mathcal A_x=\{m:R_m<x<R_{m/P^+(m)}\}\) on squarefree labels, (1) gives
\[
 \sum_{\substack{m\in\mathcal A_x,\ p=P^+(m)>P\\
       \#\{q\mid m:(\log p)^A<q<p\}\le J}}\frac1m
   \ll_{x,A,J}P^{-1/2-\delta}. \tag{2}
\]
Thus arbitrary values of the bounded number of exceptional primes, through the actual crossing prime, are accommodated. The unrestricted antichain has a logarithmic gain below \(P^{-1/2}\) in the companion calculation.

## Proof of (1)

All interval widths below may have fixed constant multiples. Nonattainment gives \(|R_v-x|\ge1/(bv)\) for every squarefree \(v\). The same separation holds whenever \(R_v>x\) in the one-sided variant.

First discard primes above \(H\). On the event in (1) at most \(J\) such primes are selected for large \(H\), since \(Y<H\). Removing them changes the ratio by at most \(J/H\), using the elementary product difference bound. The reduced label is still on the right if the original hit was on the right. Ignoring the distribution of the removed bits only enlarges the probability bound. We can thus use a prefix through \(Z'\le H\), with \(D\) replaced by \(D+J\). Write it as \(Z\) below. In particular rational separation implies \(n\ge c_{b,D,J} H\) for every remaining hit.

We repeatedly use the following counting step. If a deterministically selected divisor \(d\mid n\) is deleted, the retained ratio \(R_u\), \(u=n/d\), satisfies \(R_u\ge x/2\) for large \(H\). For fixed \(u\), the candidate ratios \(R_d\) lie in an interval of length \(O_{x,D,J}(1/H)\), and \(R_d\ge x/2\). Distinct squarefree labels give distinct ratios, by the valuation at the largest prime not common to them. For \(L\le d\le2L\), reduced denominators at most \(2L\) give spacing at least \(1/(4L^2)\). Thus the sum of \(1/\varphi(d)\) over the allowable divisors in a dyad is \(O(1/L+L/H)\). The original atom is exactly \(V(Z)/[\varphi(u)\varphi(d)]\), where \(V(z)=\prod_{p\le z}(1-1/p)\). Restrictions on the retained label may be imposed after summing this dyadic bound.

Let \(s=\min(1/2,1/(2A))\), so \(As<1\). Proceed by induction on \(J\). Set \(\eta=1/[8(J+1)]\). Call a selected factor macroscopic for this proof if \(p\ge H^\eta\), and write \(M\) for the product of all such factors. For large \(H\) these factors exceed \(Y\). Let \(w\) be the product of selected primes in \(Y<p<H^\eta\), so \(w\le H^{J\eta}\).

If \(M<\sqrt H\), the product \(n/w\ge cH^{1-J\eta}>\sqrt H\) consists of \(M\) and the factors at most \(Y\). Start \(d\) at \(M\) and append those small primes in increasing order until first reaching \(\sqrt H\). Then
\[
 \sqrt H\le d\le \sqrt H\max(1,Y).
\]
The retained \(u=n/d\) contains no macroscopic primes. Its factor \(u_0\) consisting of the primes at most \(Y\) satisfies \(u_0=u/w\ge H^{1/2-J\eta-o(1)}\). The sum of the dyadic Farey bounds for this \(d\) range is \(H^{-1/2+o(1)}\).

Sum the remaining exact weights \(V(Z)/\varphi(u)\) over labels with this large smooth factor. The \(s\)-moment factor from the primes at most \(\min(Y,Z)\) is
\[
 \prod_{p\le\min(Y,Z)}(1-1/p)\left(1+\frac{p^s}{p-1}\right)
 \le \exp(O_s(1+Y^s))=H^{o(1)}.
\]
The unrestricted normalized factor from every other prime is exactly one. Markov's inequality gives a further factor \(H^{-s(1/2-J\eta)+o(1)}\). In particular this case is \(O(H^{-1/2-s/4})\). For \(J=0\) it covers every hit and establishes the induction base.

Suppose \(M\ge\sqrt H\). Order the macroscopic primes decreasingly and write \(d_-\) for the initial product just below \(\sqrt H\), followed by \(d_+=d_-q\ge\sqrt H\). Choose whichever of \(d_-,d_+\) is closer to \(\sqrt H\) multiplicatively, preferring \(d_+\) at equality. Then
\[
 \sqrt{H/q}\le d\le\sqrt{Hq}.
\]
The divisor is nonempty. The only potential exception is \(d_-=1\), but then \(\sqrt H\le q\le H\) makes \(d_+=q\) at least as close. Every deleted prime is at least \(q\), and \(H^\eta\le q\le H\). Consequently the retained \(v=n/d\) has at most \(J-1\) factors above \(Y\) and satisfies \(|R_v-x|\le(D+2J)/q\). In the right-sided version it remains strictly above \(x\).

Sort \(q\) into dyads \(Q\le q<2Q\), \(Q\ge H^\eta/2\). Summing the Farey bounds geometrically over the full possible divisor range in this dyad costs \(O(\sqrt{Q/H})\) for each \(v\). The sum with weights \(V(Z)/\varphi(v)\) over the retained coarse hits is an ordinary prefix probability. At accuracy \(1/Q\) the previous induction statement applies: \(Z\le H\le Q^{2/\eta}\) and \(Y\le C_\eta(\log Q)^A\), with constants independent of \(H,Q\). Its bound is \(O(Q^{-1/2-\delta(A,J-1)})\). The product is \(O(H^{-1/2}Q^{-\delta(A,J-1)})\). There are \(O(\log H)\) dyads; this gives a uniform fixed gain. For instance one may start with \(\delta(A,0)=s/4\) and take
\[
 \delta(A,J)=\min\bigl(s/4,\ \eta\,\delta(A,J-1)/2\bigr)
 \qquad (J\ge1).
\]
This proves (1).

For (2), a first crossing with terminal \(p\) occurs with probability \(p^{-1}\) times the prefix mass of \(0<R_{<p}-x\le x/(p-1)\). Its disjoint cylinders have weights \(V(p)/\varphi(m)\) and \(R_m<x\). Restrict both sides by the stated condition on the nonterminal support. Equation (1) at \(H=p\) bounds the reciprocal sum with this specific \(p\) by \(O(p^{-3/2-\delta}\log p)\). Summing over primes proves (2).

## A consequence over two separated prime ranges

For the full law, fix sufficiently small \(\xi>0\) depending on \(A,J\). The mass of an \(h\)-window at \(x\) with at most \(J\) selected primes in
\(( (\log H)^A,H^{1-\xi}]\) is \(O(H^{-1/2-\delta'})\) for some \(\delta'>0\). Indeed the prefix through \(H^3\) has rank at most \(6\log H/\log\log H\) outside an \(O(H^{-3})\) event. The later multiplicative loss is at most \(h\) outside an \(O(H^{-2})\) event by Markov. Discarding the selected primes past \(H^{1-\xi}\) in that prefix widens the ratio window to \(O(H^{-1+\xi}\log H)\). Apply (1) at this accuracy: the prefix cap remains at most a fixed power and its smooth threshold remains a fixed multiple of the allowed cutoff. Since \((1-\xi)(1/2+\delta)>1/2\) for small \(\xi\), the claimed gain follows.

In particular, combine this consequence at count \(J+1\) with the companion two-mark estimate on \([H^{1/5+\epsilon},H^{1-\xi}]\), with \(0<\epsilon<1/5\). Outside a contribution \(O(H^{-1/2-\delta''})\), any remaining hit has more than \(J\) marks in \(((\log H)^A,H^{1/5+\epsilon})\) and at most one in the upper medium band. Here \(J,A,\epsilon\) are fixed in advance, and the power gain may depend on them. This restricts the possible carriers of square-root-size mass. It does not establish the zero-slope condition \(P S_x(P)\to0\).
