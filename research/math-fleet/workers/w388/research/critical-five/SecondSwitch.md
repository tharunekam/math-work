# A second replacement gives a strict improvement over \(11/25\)

Let \(P\) consist of the primes congruent to 2 or 3 modulo 5. There is an absolute \(d>0\) such that the residue-covering function satisfies
\[
 \liminf_{x\to\infty}Y_P(x)/x\geq(2/5)(1.1+d)>11/25 .
\]
The constant \(d\) in this argument is positive and unspecified. The previous [first replacement](SwitchSaturation.md) gives the explicit \(11/25\) lower bound. This deduction uses the same unconditional Green–Tao prime-forms theorem, an ordinary upper-bound sieve and the Aharoni–Haxell theorem. The unrestricted Jacobsthal asymptotic is open. [Green–Tao, Corollary 1.7](https://arxiv.org/pdf/math/0606088) · [Kurlberg–Lester–Rosenzweig, Theorem 2.2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3CCB969E058792C1803466AE0EF29136/S2050509423000336a.pdf)

## The limit of the first replacement

A single private-site replacement takes three distinct natural rows. One row through two internal signed primes covers both their former sites, another covers its original prime site, and the third is used on one arbitrary external point. In the centered progression \(5(j-N)+2\) of height \(H=(1+\epsilon)x+O(1)\), a payer \(p\) with only its signed prime site private must satisfy \(11p\geq H-O(1)\). Otherwise its signed \(11p\) site has no other divisor from \(P\). Two distinct internal signed odd prime sites in a common \(p\)-row have index separation at least \(2p\) and at most \(2x/5\); hence \(p\leq x/5\). Thus at most \((1/5-(1+\epsilon)/11+o(1))x/(2\log x)\) such disjoint payers can patch single external points. There are \((\epsilon/2+o(1))x/\log x\) actual external signed primes. Within this scheme the required inequality is \(\epsilon\leq1/10\).

## Paying for two private sites

For the new replacement assume \(H=(1.1+d)x+O(1)\) with \(0<d<0.01\). Choose prime quadruples \(p,a,b,c\) satisfying
\[
 .060x<p<.061x,\quad .90x<a<.91x,\quad
 b=a-10p,\quad c=30p-a.
\]
Require \(p\equiv2,\ a\equiv3\bmod5\); then \(b\equiv3,\ c\equiv2\bmod5\). Also fix \(p\equiv1,\ a\equiv2\bmod101\), so \(b\equiv93,\ c\equiv28\bmod101\). Their ranges place \(b\) between \(.29x\) and \(.31x\) and \(c\) between \(.89x\) and \(.93x\).

Every cofactor of the new payer in a signed site has size less than 19. Among positive integers at most 18 coprime to 5, only \(1,11\) have no divisor in \(\{2,3,7,13,17\}\). These five small rows always stay at their natural affine residues. Thus at most the signed \(p,11p\) sites need other protection when \(p\) moves. Since \(11\equiv1\bmod5\), each cofactor gives just one compatible sign. Each large recipient \(a,b,c\) has only its own signed prime site private, by the earlier cofactor argument. The corresponding signed values are \(-a,-b,+c\); their consecutive differences are \(10p,20p\), so their three indices lie in the same \(p\)-row. Move \(p\) onto these three sites. Two of \(a,b,c\) can cover the old \(p,11p\) sites and the third can handle any external hole. This works simultaneously for vertex-disjoint quadruples. An absent \(11p\) site would only save a repair.

There are \(\gg x^2/(\log x)^4\) quadruples. After making the indicated mod-505 substitutions the four forms have rank 2 and are pairwise nonparallel, hence codimension 2 satisfies Green–Tao's unconditional Corollary 1.7. The displayed range is an open rectangle of positive area. All local factors are positive. At 2 take \(a,p\) odd, at 3 choose \(p,a\) nonzero and different, and at 5 and 101 the fixed residues are all units. At every other prime take \(p\ne0\) and choose \(a\) outside \(0,10p,30p\). The local product converges to a positive value by pairwise nonparallelism away from finitely many primes.

At any given prime vertex the number of incident quadruples is \(O(x/(\log x)^3)\), uniformly. The three remaining primes are affine forms in one independent integer. Freezing \(p\) gives \(a,a-10p,30p-a\). Freezing \(a\) gives \(p,a-10p,30p-a\). Freezing \(b\) gives \(p,b+10p,20p-b\). Freezing \(c\) gives \(p,30p-c,20p-c\). Apart from divisors of 30 or of the frozen prime, the forbidden root classes for the three forms are distinct. Apply a dimension-three upper sieve in the free integer to primes \(\ell\leq x^{1/40}\), omitting \(2,3,5,101\). Every frozen prime exceeds that cutoff. The sifted product is \(O((\log x)^{-3})\), with absolute local constants. Use level \(x^{1/2}\), so the fixed level ratio 20 exceeds the fundamental-lemma threshold. By CRT the remainders are \(O(3^{\omega(n)})\) at squarefree divisors \(n\); their sum to this level is \(O(\sqrt x(1+\log x)^2)\) by the elementary ternary divisor bound. The restricted prime vertices meet the necessary size condition. The four role ranges and congruences distinguish the vertices, or one may sum the four degree bounds. Greedily removing at most four maximum degrees per chosen edge therefore produces at least \(c_2 x/\log x\) disjoint quadruples for some fixed \(c_2>0\). The constant \(c_2\) is independent of \(d\).

## Keeping the two collections disjoint

For the original three-prime replacements take payers in
\[
 \left((1.1+d)/11+\tau,\ 1/5-\tau\right)x .
\]
Take a sufficiently small fixed \(\tau>0\) and \(|q-5p|<hx\) with \(h=\tau\). The first-program recipients are above \(x/2\). Exclude the two residues \(U=\{2,28\}\bmod101\) from both recipient roles. This handles all possible collisions with the second-program \(a,c\). Its \(b,p\) lie below the recipient band and outside the first payer band. Thus all rows touched by the two programs are disjoint.

Here is the first-moment and variance detail after this exclusion. For each fixed nonzero payer residue \(s\bmod101\), the potential \(q\)-residue is any of the 99 classes distinct from \(0,10s\). Then \(r=10p-q\). Requiring \(q,r\notin U\) excludes at most four further classes. Write \(f_s\geq95/99\) for the resulting fraction of the original 99. Conditional on this payer residue, the edge coefficient changes by exactly \(f_s\). In the shared-payer five-form system the two \(q_i\)-residues are independent after fixing \(s\), so its factor changes by \(f_s^2\). This can also be derived by summing the finitely many allowed mod-505 progressions. All other local factors and the strip widths stay the same. The common payer predicted degree \(D\) in SwitchSaturation.md becomes \(f_sD\) on each class; after centering, the first and second moments cancel as before, giving total variance \(o(x^3/(\log x)^5)\). PNT for each fixed class supplies its vertex count. Thus only \(o(x/\log x)\) payers start below \(0.94D\). The original recipient upper predictions and their variance bound remain applicable since deleting pairs can only lower degrees. Delete high recipients above \(0.43D\), with total lost incidences \(o(x^2/(\log x)^3)\), and then discard those \(o(x/\log x)\) payers that lose more than \(0.04D\). The resulting minimum payer degree \(0.90D\) and maximum recipient degree \(0.43D\) satisfy the same Aharoni–Haxell criterion. Hence all but \(o(x/\log x)\) first-program payers can still be matched.

At height \((1.1+d)x+O(1)\), these first-program payers have only one private site because of their new lower edge above \((1.1+d)x/11\). After both replacements, the number of free primes minus the number of external prime holes, divided by \(x/\log x\), is at least
\[
 \tfrac12\big(1/5-(1.1+d)/11-2\tau\big)+c_2-(.1+d)/2+o(1)
 =c_2-\tau-6d/11+o(1).
\]
Choose fixed \(d,\tau>0\) small enough that this margin is positive. Each remaining external hole gets its own free prime. This yields the claimed strict improvement for the fixed half-density support and explains which extra finite configuration crosses the first method's ceiling.
