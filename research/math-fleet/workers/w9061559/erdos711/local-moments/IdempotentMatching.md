# Matching distinct multiples at idempotent shifts

Write \(Q_N=\operatorname{lcm}(1,\ldots,N)\). Let \(W_{\rm id}(N)\) be the least positive integer \(W\) such that for every integer \(m\) with \(m^2\equiv m\pmod{Q_N}\), the \(W\) integers \(m+1,\ldots,m+W\) contain pairwise distinct representatives, one multiple of each \(d=1,\ldots,N\). Thus \(m\) is the integer immediately before the interval. All widths below count slots. A congruence class of permitted \(m\) has arbitrarily large positive representatives.

For a row set \(D\), write
\[
 U(D;m,H)=\{1\le y\le H: d\mid m+y\text{ for some }d\in D\}.
\]
Hall's theorem gives a matching precisely when every row set satisfies \(|U(D;m,H)|\ge |D|\). The proof uses the Chinese remainder description of an idempotent as a choice of \(0\) or \(1\) on each maximal prime power in \(Q_N\).

## Two-sided bound

For every sufficiently large \(N\), with natural logarithms,
\[
 N\exp\!\left[\left(\frac{\log 2}{2}-o(1)\right)
        \frac{\log\log N}{\log\log\log N}\right]
 \ \le\ W_{\rm id}(N)\ \le\
 N\exp\!\left[\left(2\log 2+o(1)\right)
        \frac{\log N}{\log\log N}\right].
\]
Consequently \(W_{\rm id}(N)/N\to\infty\) and \(\log W_{\rm id}(N)/\log N\to1\). The restricted family of shifts therefore already requires an unbounded multiple of \(N\).

**Upper bound.** If \(d\mid m+y\), then \(d\mid m(m-1)\), so \(d\mid y(y+1)\). Consequently at most \(\tau(y(y+1))\) rows meet the positive slot \(y\), where \(\tau\) counts positive divisors. In \(W=Nb\) slots, every \(d\le N\) meets at least \(\lfloor W/d\rfloor\ge b\) slots. Counting incidences for any \(D\) gives
\[
 b|D|\ \le\ |U(D;m,W)|\,\max_{1\le y\le W}\tau(y(y+1)).
\]
For any fixed \(\delta>0\), set \(b=\lceil\exp((2\log 2+\delta)\log N/\log\log N)\rceil\). Wigert's upper bound on the divisor function gives \(\log\max_{a\le X}\tau(a)\le(\log 2+o(1))\log X/\log\log X\). Here \(X=W(W+1)\) has \(\log X=(2+o(1))\log N\), so the displayed maximum is at most \(b\) for all sufficiently large \(N\). Hall applies. Letting \(\delta\) tend to zero gives the stated constant.

## Prime-row embedding and the lower bound

Suppose a nonempty set \(\mathcal P\) of primes at most \(n\) fails Hall in the \(H\) slots following \(z\). Put \(P=\prod_{p\in\mathcal P}p\). Choose \(L\ge2\) in the residue class modulo \(P\) specified by
\[
 L\equiv1\pmod p\quad(p\mid z),\qquad Lz\equiv-1\pmod p\quad(p\nmid z).
\]
This class exists by CRT and is coprime to \(P\). Take any \(N\ge Ln\). Choose \(m\) idempotent modulo \(Q_N\), assigning \(1\) on maximal prime-power components above primes dividing \(L\), and assigning \(1\) above \(p\in\mathcal P\) dividing \(z\) and \(0\) above the remaining \(p\in\mathcal P\). Other components are free.

Every hit of a scaled row \(Lp\) has \(L\mid m+y\). Since \(m\equiv1\pmod L\), the possible positions in \(1\le y\le LH\) are exactly \(y=Lk-1\) with \(1\le k\le H\). At each such position \(m+y\equiv L(k+z)\pmod p\). As \((L,p)=1\), the row \(Lp\) hits \(Lk-1\) precisely when \(p\mid k+z\). Thus
\[
 U(L\mathcal P;m,LH)=\{Lk-1:k\in U(\mathcal P;z,H)\}.
\]
The strict Hall deficit persists, and \(W_{\rm id}(N)\ge LH+1\).

Let \(h_{\mathbb P}(n)\) denote the least slot count that works at every shift for the primes at most \(n\). Take \(H=h_{\mathbb P}(n)-1\) and choose a deficient prime set at a witnessing shift. For fixed \(n\), choose the largest admissible \(L\le N/n\). The loss \(N/n-L\) is less than \(P\) once \(N\) is sufficiently large. Hence \(\liminf_{N\to\infty}W_{\rm id}(N)/N\ge H/n\) for each \(n\). Ruzsa's divergence of \(h_{\mathbb P}(n)/n\) already proves qualitative divergence here.

For the quantitative bound choose \(n=\lfloor(\log N)/2\rfloor\). The prime number theorem gives \(P\le\prod_{p\le n}p=\exp((1+o(1))n)=N^{1/2+o(1)}\), uniformly for every witness. Thus \(Ln/N=1-o(1)\), including for a different witness at each \(N\). Chen and Korsky's Theorem 1.3 gives
\[
 h_{\mathbb P}(n)\ge n\exp\!\left[\left(\tfrac12\log2-o(1)\right)\frac{\log n}{\log\log n}\right].
\]
Substitution into \(W_{\rm id}(N)\ge L(h_{\mathbb P}(n)-1)+1\) proves the lower bound for every sufficiently large \(N\).

## Embedding arbitrary prime powers and composite rows

More generally, let \(D\subseteq\{1,\ldots,n\}\), \(P=\operatorname{lcm}(D)\ge2\), and fix any shift \(z\) and width \(H\ge1\). There are integers \(L\ge2\), \(0<A<L\) and, for every \(N\ge Ln\), an idempotent \(m\bmod Q_N\) such that for every \(d\in D\) the exact set of positions hit by \(Ld\) is
\[
 \{Lk-A:1\le k\le H,\ d\mid z+k\}.
\]
The dilations \(L\) can be taken from one arithmetic progression of spacing at most \(4P^3\).

Choose a prime \(P<u<2P\) by Bertrand's postulate and the unique \(j\in\{1,\ldots,P\}\) with \(j\equiv1-uz\pmod P\). Since \(j<u\), it is coprime to \(u\). Choose \(v\ge2\) satisfying \(vj\equiv-1\pmod u\) and \(v\equiv-1\pmod P\). These simultaneous congruences determine a unit class modulo \(uP\). Put \(L=uv,\ A=vj+1\). Then \(0<A<L\), \((L,P)=1\), and
\[
 A\equiv0\pmod u,\qquad A\equiv1\pmod v,\qquad
 A+Lz=v(j+uz)+1\equiv0\pmod P.
\]
Choose \(m\) by setting the idempotent component to zero at every prime dividing \(uP\) and to one at every prime dividing \(v\). These assignments are compatible, apply to the full maximal prime powers, and imply \(m\equiv A\pmod L\), \(m\equiv0\pmod P\). Thus hits are confined to \(y=Lk-A\) for \(1\le k\le H\). At such a slot \(m+y\equiv L(k+z)\pmod d\). Coprimality of \(L\) to \(d\) proves the assertion for every prime power in \(d\) simultaneously. Increasing \(v\) by \(uP\) increases \(L\) by \(u^2P<4P^3\). The case \(P=1\) has only the row \(1\) and admits no Hall obstruction for \(H\ge1\).

## A counting limit on a uniform affine transfer

Put \(P=\prod_{p\le n}p\). Suppose a transfer must handle *every* shift \(z\bmod P\) using some \(1\le L\le M\), \((L,P)=1\), \(0\le A<L\), and an idempotent \(e\bmod P\) satisfying \(Lz+A\equiv e\pmod P\). For every admissible \((L,A,e)\) there is only one such \(z\bmod P\). There are \(2^{\pi(n)}\) choices of \(e\), so these choices cover at most \(2^{\pi(n)}M(M+1)/2\) residues. Covering all \(P\) residues requires \(\log M\ge(1/2-o(1))n\), since \(\log P\sim n\) and \(\pi(n)=o(n)\). This bound concerns uniform coverage of all shifts. A transfer that only needs deficient shifts can have different costs.

## References and scope

- Kaizhe Chen and Samuel Korsky, *Improved Bounds for Distinct Multiples in Intervals*, Theorem 1.3 and §1, including the attribution to Ruzsa. Their interval uses the same count of consecutive integers. The prime lower bound adapts the quadratic-residue construction of Green and Ruzsa. [arXiv:2607.26450v2](https://arxiv.org/html/2607.26450v2)
- The upper bound uses the classical maximal-order theorem of Wigert for \(\tau\). A modern reference recalling its constant is Paul Pollack, *The maximal size of the k-fold divisor function for very large k*, Journal of the Ramanujan Mathematical Society **35** (2020), 341–345. [Journal record](https://www.mathjournals.org/jrms/2020-035-004/2020-035-004-005.html)

The transfer lemmas and both deductions above are mathematical proofs on paper. They establish the specified idempotent-shift result. The unrestricted matching problem permits arbitrary residues at every maximal prime power.
