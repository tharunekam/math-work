# An extendible cylinder from actual long covers

Fix \(0<\alpha<1\), \(0<c<1\), \(L=\log y\), \(z=y^\alpha\), and \(w=y/L^c\). There is a fixed \(\eta=\eta(\alpha)>0\) with the following property for all sufficiently large \(y\). Set
\[
 T=z\exp(-\eta L^{1-c}).
\]
There exists an assignment at primes through \(T\) for which **every** assignment on \(T<p\le z\) admits a completion at \(z<p\le w\) covering \([1,y]\). Consequently the uniform probability that a prefix through \(z\) admits a full continuation is at least \(\exp(-(1+o(1))T)\). The lower bound permits a condition at every prime in a set whose product fits within the translational slack described below.

Take \(w'=w/2\). Ford, Green, Konyagin, Maynard and Tao give a genuine covering of \(N\) consecutive positions with the primes through \(w'\), where \(N\gg w'\log w'\log_3 w'/\log_2 w'\gg y\) in the sense that \(N/y\to\infty\). Restrict to \(y\) consecutive positions and translate the interval to \([1,y]\). Fix its original residues through \(T\), keep its residues at \(z<p\le w'\), and replace the classes at every \(T<p\le z\) by arbitrary new ones.

Every uncovered point was in an original row at some reset prime \(p\) and escaped all the unchanged primes through \(T\). On that original progression of \(H=y/p+O(1)\) consecutive quotient indices, each fixed prime through \(T\) forbids one class. Here \(H=y^{1-\alpha+o(1)}\), and \(T=y^{\alpha+o(1)}\), so a one-dimensional upper sieve gives \(O_\alpha(H/L)\) survivors uniformly; sieve, for example, through \(\min(T,H^{1/4})\). Summing over the reset primes gives the loss bound
\[
 O_\alpha\left(\frac{y}{L}\sum_{T<p\le z}\frac1p\right)
 \ll_\alpha \frac{y}{L^2}\,(1+\log(z/T)).
\]
For the last inequality, partition into dyadic prime bands and apply the usual uniform \(\pi(v)\ll v/\log v\); throughout \(\log p\asymp_\alpha L\). The reserve \(w'<p\le w\) has \((1+o(1))y/(2L^{1+c})\) distinct primes. For sufficiently small \(\eta\) this reserve pays for a distinct fresh prime per uncovered point, including the smaller error \(O_\alpha(y/L^2)\). These repairs work for every reset assignment, even simultaneously choosing the same reserved rows that repair the union of all original lost sites. The prime number theorem gives \(\prod_{p\le T}p=\exp((1+o(1))T)\), proving the unconditional probability lower bound.

More generally let \(F\) be any set of primes through \(T\) with \(\prod_{p\in F}p\le N-y+1\). An arbitrary prescription of the classes at \(F\) can be matched before the reset. If the original classes are \(a_p\) and the desired classes are \(b_p\), choose an integer \(0\le t<\prod_{p\in F}p\) satisfying \(t\equiv a_p-b_p\pmod p\) by CRT. The translated subinterval \([t+1,t+y]\) lies within the original covered interval and induces the desired classes at \(F\). The preceding construction then fixes only the remaining primes through \(T\). The conditional probability lower bound now equals \(\prod_{p\le T,\ p\notin F}p^{-1}\). In particular one may prescribe every prime through any fixed \((1-\epsilon)\log y\). This conditioning permits some arbitrary small phases on the existence side, while TypicalPrimorialGap.md gives a uniform rarity upper bound even after prescribing all primes to \((\log y)^4\).

For \(\alpha=1/2,c=0.9\), these two results bound the same fraction between \(\exp[-(1+o(1))y^{1/2}e^{-\eta(\log y)^{0.1}}]\) and \(\exp[-(\log y)^{1+d}]\) with some fixed \(d>0\). The lower bound uses an actual long covering rather than a probabilistic prediction. The two exponents are far apart and the gap maximum remains open. For the supplied covering theorem see K. Ford, B. Green, S. Konyagin, J. Maynard and T. Tao, *Long gaps between primes*, https://doi.org/10.1090/jams/876 .

## A deleted middle band at the original long-gap scale

The repair argument supports a wider deterministic conclusion. Fix \(0<\epsilon<1/2\). There are absolute \(b>0\) and \(\eta_\epsilon>0\) such that, for all sufficiently large \(w\), the interval of length
\[
 y=\left\lfloor b w\log w\,\frac{\log_3 w}{\log_2 w}\right\rfloor
\]
can be covered using primes through \(w\) while omitting **any prescribed** family \(B\) of primes in \([y^\epsilon,y^{1-\epsilon}]\) satisfying
\[
 \sum_{p\in B}1/p \le \eta_\epsilon\, w/y.
\]
Choose \(b\) small enough that the ordinary FGKMT cover through \(w/2\) has length at least \(2y\). All primes below \(y^\epsilon\) can be left unchanged, apart from a possible boundary prime, which can be avoided by retaining only primes below \(y^{\epsilon/2}\) in the upper-sieve estimate. Every erased row has \(H=y/p+O(1)\ge y^{\epsilon}+O(1)\) consecutive quotient coordinates. Sieving these with the retained primes below \(y^{\epsilon/2}\) leaves \(O_\epsilon(H/\log y)\) sites, uniformly in its old class; the dimension-one upper bound can use a fixed smaller power of \(H\) when necessary. All lost sites together therefore number at most \(C_\epsilon(y/\log y)\sum_{p\in B}1/p\). For small enough \(\eta_\epsilon\) the fresh primes in \((w/2,w]\) cover this union one by one. Since \(y^{1-\epsilon}<w/2\) eventually, none of the repair primes lie in the deleted family. The same assignment covers the interval regardless of any future classes imposed on \(B\).

For example, fix \(\alpha\in(\epsilon,1-\epsilon)\). One may omit every prime from \(y^\alpha\exp[-h]\) through \(y^\alpha\), with \(h=d_\epsilon\log_2 w/\log_3 w\) for a sufficiently small constant \(d_\epsilon>0\). The dyadic prime-harmonic bound gives \(\sum1/p\ll_\epsilon(h+1)/\log y\), and \(w/y\asymp (\log_2 w)/(\log w\,\log_3 w)\). This gives a genuinely missing prime band of multiplicative width tending to infinity at the published unconstrained lower scale. It preserves that scale up to its unspecified multiplicative constant. The same proof works for multiple arbitrary middle bands under the summed harmonic budget. A translated subinterval permits the earlier CRT prescription at small primes whenever its primorial fits the slack.
