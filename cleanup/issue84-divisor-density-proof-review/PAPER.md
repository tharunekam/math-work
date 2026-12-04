# Natural densities for the alternating sum of divisors

**Abstract.** Let \(\chi(n)\) be the alternating sum of the divisors of \(n\) in decreasing order, starting with \(+n\). We prove that both \(\chi(n)/n\) and \(1-\chi(n)/n-\varphi(n)/n\) have continuous limiting distribution functions. It follows that the set of integers satisfying \(n-\chi(n)>\varphi(n)\) has a natural density, and that some strict upper level set of \(\chi(n)/n\) has natural density exactly \(1/2\). These conclusions answer density questions recorded in OEIS A382837 and A071324. The proof uses the order of the divisors of \(Sp\) when \(p\) is a prime greater than \(S\).

## 1. The two density questions

For \(n\ge1\), list its positive divisors as \(1=d_1<\cdots<d_k=n\), and put

\[
\chi(n)=\sum_{j=0}^{k-1}(-1)^j d_{k-j},\qquad
A(n)=\frac{\chi(n)}n,\qquad P(n)=\frac{\varphi(n)}n,\qquad
D(n)=1-A(n)-P(n).
\]

Here \(\varphi\) is Euler's totient function and \(\chi(1)=1\), the convention of OEIS A071324. Atanassov set \(\chi(1)=0\) in his original paper [1]. Changing this single value has no effect on a natural density.

**Theorem 1.** For \(W=A\) and for \(W=D\), there is a continuous distribution function \(F_W\) such that, for every \(t\in\mathbb R\),

\[
\lim_{X\to\infty}\frac1X\#\{1\le n\le X:W(n)\le t\}=F_W(t).
\]

**Corollary 2.** The set \(\{n\ge1:n-\chi(n)>\varphi(n)\}\) has a natural density. This density is at least \(1/210\).

**Corollary 3.** There exists \(m\in[1/2,1]\) such that

\[
\lim_{X\to\infty}\frac1X\#\{1\le n\le X:\chi(n)/n>m\}=\frac12.
\]

The density in Corollary 2 is asked about in the comments to A382837 [2]. Jaiswal proved that every multiple of the ninth primorial satisfies the strict inequality [3]. Ianakiev recorded the stronger progression of multiples of \(210\) [2]. Such progressions give lower density bounds. Corollary 2 establishes the existence of the limit itself. Corollary 3 answers Jaiswal's question of April 16, 2025 in A071324 [4]. The finite-data estimates in the two OEIS entries do not enter the proof.

## 2. Periodic approximation and the limiting laws

The involution \(d\mapsto n/d\) reverses the ordered divisors. Thus

\[
A(n)=\sum_{j=1}^k\frac{(-1)^{j-1}}{d_j}.
\tag{1}
\]

For an integer \(T\ge2\), let \(A_T(n)\) be the truncation of (1) to \(d_j\le T\), and let \(P_T(n)=\prod_{p\le T,\,p\mid n}(1-1/p)\), where \(p\) always denotes a prime. Both functions are periodic with period \(\operatorname{lcm}(1,\ldots,T)\). The alternating series estimate and the product formula for \(\varphi\) give

\[
|A(n)-A_T(n)|\le T^{-1},\qquad
0\le P_T(n)-P(n)\le\sum_{\substack{p>T\\p\mid n}}\frac1p.
\tag{2}
\]

For the product bound use \(1-\prod_j(1-u_j)\le\sum_j u_j\) for \(0\le u_j\le1\). Averaging the last sum over \(1\le n\le X\) gives at most \(\sum_{p>T}p^{-2}\le1/T\), since \(\lfloor X/p\rfloor/X\le1/p\).

On a countable product probability space, take independent nonnegative integer coordinates \(v_p\) with \(\Pr(v_p\ge e)=p^{-e}\) for \(e\ge0\). These geometric marginal laws define the product measure [5]. For an outcome \(\omega\), say that \(d\mid\omega\) if the exponent of every \(p\) in \(d\) is at most \(v_p(\omega)\). This notation specifies a random set of divisors. In particular, \(p\mid\omega\) has probability \(1/p\).

Define \(A_T(\omega)\) and \(P_T(\omega)\) by the same finite divisibility tests as before. The Chinese remainder theorem identifies their joint law with the distribution of \((A_T(n),P_T(n))\) over one complete period. Indeed, for each prime power \(p^e\) in the period, the truncated valuation of a uniformly chosen residue modulo \(p^e\) has tail probability \(p^{-j}\) for \(0\le j\le e\), and these truncated valuations are independent across primes.

The alternating sum over the increasing divisors of \(\omega\) converges, whether the divisor set is finite or infinite. Denote it by \(A(\omega)\). The products \(P_T(\omega)\) decrease to a limit \(P(\omega)\). Put \(D(\omega)=1-A(\omega)-P(\omega)\). Both bounds in (2) hold on the product space, and the expected sum on the right is at most \(\sum_{p>T}p^{-2}\le1/T\).

For either \(W=A\) or \(W=D\), let \(W_T=A_T\) or \(W_T=1-A_T-P_T\), respectively. If \(f\) is bounded and Lipschitz with constant \(L\), replacing \(f(W)\) with \(f(W_T)\) changes either an integer average or the model expectation by at most \(2L/T\). The averages of \(f(W_T(n))\) converge to its expectation by periodicity. Letting \(T\to\infty\) gives

\[
\lim_{X\to\infty}\frac1X\sum_{n\le X}f(W(n))
=\mathbb E f(W(\omega)).
\tag{3}
\]

It remains to prove that \(W(\omega)\) assigns probability zero to every individual value.

## 3. The effect of one large prime

If \(p>S\) is prime, the divisors of \(Sp\) in increasing order are the divisors of \(S\), followed by those same divisors multiplied by \(p\). Write \(\tau(S)\) for their number in the first block. Formula (1) now gives the exact changes

\[
\begin{aligned}
A(Sp)-A(S)&=\frac{(-1)^{\tau(S)}A(S)}p,\\
D(Sp)-D(S)&=\frac{P(S)-(-1)^{\tau(S)}A(S)}p.
\end{aligned}
\tag{4}
\]

Related factorizations for integers with widely separated prime factors were studied by Caragiu and Swieringa [6].

If \(q\) is the smallest prime factor of \(S>1\), then \(1,q\) are its first two divisors. Alternation gives \(1\ge A(S)\ge1-1/q\ge1/2\). Also \(A(1)=1\). If there is another prime factor \(r\le R\), then

\[
A(S)-P(S)\ge (1-1/q)-(1-1/q)(1-1/r)
=\frac{1-1/q}{r}\ge\frac1{2R}.
\]

Consequently, for either \(W\), whenever \(S\) has at least two distinct prime factors at most \(R\) and \(p>S\),

\[
|W(Sp)-W(S)|\ge\frac1{2Rp}.
\tag{5}
\]

For \(W=A\), (4) actually gives \(1/(2p)\) for every \(S\). Using the common bound (5) lets us treat the two functions together.

## 4. Absence of atoms

We need two elementary estimates on primes. For every integer \(N\ge2\),

\[
\sum_{p\le N}\frac{\log p}{p}\le 2\log N,\qquad
\sum_p\frac1p=\infty.
\tag{6}
\]

For the first bound, each prime \(p\le N\) divides \(\lfloor N/p\rfloor\ge N/(2p)\) of the integers up through \(N\), and \(\sum_{p\mid n}\log p\le\log n\). Summing over \(n\le N\) proves the inequality. For Euler's divergence [7], unique factorization gives

\[
\sum_{n\le N}\frac1n
\le\prod_{p\le N}(1-1/p)^{-1}
\le\exp\!\left(2\sum_{p\le N}1/p\right).
\]

The harmonic sums diverge, and the last bound uses \(-\log(1-u)\le2u\) for \(0\le u\le1/2\).

Fix \(W\in\{A,D\}\) and \(t\in\mathbb R\). Suppose the event \(E=\{\omega:W(\omega)=t\}\) has probability \(\eta>0\). Choose \(R\) large enough that with probability greater than \(1-\eta/8\) at least two primes \(p\le R\) divide \(\omega\). Indeed, the probability of zero or one such prime is

\[
\prod_{p\le R}(1-1/p)
\left(1+\sum_{p\le R}\frac1{p-1}\right),
\]

which is at most \(e^{-h}(1+2h)\) for \(h=\sum_{p\le R}1/p\), and hence tends to zero. For an integer \(Y\ge R\), expose the coordinates up to \(Y\) and put \(S=\prod_{p\le Y}p^{v_p}\). Since \(\mathbb E v_p=1/(p-1)\le2/p\), (6) gives \(\mathbb E\log S\le4\log Y\). Choose an integer \(C\ge1\) with \(4/C<\eta/8\). Markov's inequality then gives \(\Pr(S>Y^C)<\eta/8\). The event \(G_Y\) that \(S\le Y^C\) and \(S\) has two distinct prime factors at most \(R\) has probability at least \(1-\eta/4\).

Set \(U=Y^{C+1}\) and let \(V\) be the smallest integer for which \(\sum_{U<p\le V}1/p\ge1/2\). Such a \(V\) exists by (6), and minimality makes the sum at most \(1\). Set \(Z=128RV\). The reciprocal sum over the whole interval \((Y,Z]\) is bounded independently of \(Y\). In fact,

\[
\sum_{Y<p\le U}\frac1p\le
\frac1{\log Y}\sum_{p\le U}\frac{\log p}p\le2(C+1),\qquad
\sum_{V<p\le Z}\frac1p\le \sum_{V<j\le Z}\frac1j\le\log(128R).
\]

Consider two events depending only on the coordinates in \((Y,Z]\).

1. \(H_0\) is the event that every one of those coordinates is zero.
2. \(H_1\) is the event that precisely one of them is nonzero, at a prime \(p\in(U,V]\), and that its value is \(1\).

Write \(M=2(C+1)+1+\log(128R)\). Independence and the preceding estimates give

\[
\Pr(H_0)=\prod_{Y<p\le Z}(1-1/p)\ge e^{-2M},
\qquad
\Pr(H_1)=\Pr(H_0)\sum_{U<p\le V}\frac1p\ge \tfrac12 e^{-2M}.
\tag{7}
\]

The factor \(1/p\) in the second expression is the ratio \(\Pr(v_p=1)/\Pr(v_p=0)\). Both events therefore have conditional probability at least \(c=\tfrac12e^{-2M}>0\) after any exposure through \(Y\), with \(c\) depending only on \(R,C\).

On \(H_0\) put \(S_0=S\), and on \(H_1\) put \(S_0=Sp\). In both cases \(\omega\) and \(S_0\) have the same divisors up through \(Z\). Therefore \(|A(\omega)-A(S_0)|\le2/Z\), irrespective of the size of \(S_0\). Conditional on all coordinates through \(Z\), the expected error in \(P\) is at most

\[
\mathbb E\!\left[\sum_{\substack{p>Z\\p\mid\omega}}p^{-1}
                  \,\middle|\,(v_p)_{p\le Z}\right]
=\sum_{p>Z}p^{-2}\le1/Z .
\]

For either \(W\), the conditional mean of \(|W(\omega)-W(S_0)|\) is at most \(3/Z\). Put \(g=1/(2RV)\). By Markov's inequality the conditional probability that this error is at least \(g/4\) is at most \(24RV/Z=3/16\), in particular less than \(1/2\).

Now fix any exposed configuration in \(G_Y\). If \(|W(S)-t|\ge g/2\), then \(H_0\) with error less than \(g/4\) excludes \(E\). If \(|W(S)-t|<g/2\), use \(H_1\). Every permissible prime satisfies \(S<p\le V\), so (5) gives \(|W(Sp)-W(S)|\ge g\). Again an error less than \(g/4\) excludes \(E\). The tail estimate holds after each possible prime is specified. Combining it with (7) proves

\[
\Pr(E^c\mid(v_p)_{p\le Y})\ge c/2
\quad\text{on }G_Y
\tag{8}
\]

for all sufficiently large \(Y\).

To see why (8) contradicts the assumption of an atom, approximate \(E\) by an event \(B\) depending on finitely many coordinates, with \(\Pr(E\mathbin{\triangle}B)<c\eta/16\). Such approximations hold for every event in the product sigma-algebra. Indeed, the events approximable in measure by finite-coordinate events form a sigma-algebra. Complements preserve the error, and a countable union is approximated first by a finite subunion using continuity of probability from below, then by finitely many cylinder approximations. The class contains all finite-coordinate events and hence the generated sigma-algebra.

Choose \(Y\) large enough to include all the coordinates defining \(B\) and to satisfy (8). We have \(\Pr(B\cap G_Y)\ge\eta-c\eta/16-\eta/4>\eta/2\). Summing (8) over the configurations in \(B\cap G_Y\) gives

\[
\Pr(B\setminus E)\ge (c/2)\Pr(B\cap G_Y)>c\eta/4,
\]

contradicting the choice of \(B\). Thus \(\Pr(W=t)=0\) for every \(t\).

## 5. The density and the median

For every \(t\), approximate the indicator of \((-\infty,t]\) from below and above by bounded Lipschitz functions that agree with it outside \((t-\varepsilon,t+\varepsilon)\). By (3) the corresponding integer averages converge to their expectations. The difference of the two expectations tends to zero with \(\varepsilon\) because \(\Pr(W=t)=0\). This proves Theorem 1 with \(F_W(t)=\Pr(W\le t)\), a continuous function.

The inequality in Corollary 2 is \(D(n)>0\), whose natural density is \(1-F_D(0)\). For completeness, the known progression of multiples of \(210\) gives the claimed lower bound directly. On this progression \(P(n)\le(1-1/2)(1-1/3)(1-1/5)(1-1/7)=8/35\). If \(4\mid n\), the first seven divisors are \(1,2,\ldots,7\), so (1) gives \(A(n)\le319/420\) and \(D(n)\ge1/84\). If \(4\nmid n\), the first six divisors are \(1,2,3,5,6,7\) and the seventh is at least \(9\). Hence \(A(n)\le4/5-1/7+1/9=242/315\) and \(D(n)\ge1/315\). Every positive multiple of \(210\) therefore belongs to the set.

Finally \(1/2\le A\le1\) in the limiting model by (1). Atomlessness gives \(F_A(1/2)=0\) and \(F_A(1)=1\). The intermediate value theorem yields an \(m\in[1/2,1]\) for which \(F_A(m)=1/2\). Theorem 1 applied to its complementary strict upper level set proves Corollary 3.

## Sources and scope

The bibliography credits the questions, the earlier arithmetic bounds, and the analytic and probabilistic inputs. A literature search completed on December 4, 2026 did not locate an earlier proof of the two density conclusions. Priority remains open to correction. The even-gap conjecture in the same A382837 entry is a separate assertion.

1. Krassimir Atanassov, “A remark on an arithmetic function. Part 2,” *Notes on Number Theory and Discrete Mathematics* **15** (2009), no. 3, 21–22. [Paper](https://nntdm.net/papers/nntdm-15/NNTDM-15-3-21-22.pdf)
2. OEIS Foundation, A382837, including the density observation and Ivan N. Ianakiev's comment of April 13, 2025 on multiples of \(210\). [Entry](https://oeis.org/A382837)
3. Shreyansh Jaiswal, “On two Conjectures by Atanassov on the Alternating sum-of-divisors function,” June 2025, Theorems 1 and 2. [Paper](https://oeis.org/A382837/a382837.pdf)
4. OEIS Foundation, A071324, including Shreyansh Jaiswal's median question of April 16, 2025. [Entry](https://oeis.org/A071324)
5. A. N. Kolmogorov, *Grundbegriffe der Wahrscheinlichkeitsrechnung* (1933), English translation *Foundations of the Theory of Probability*, Chapter III, the fundamental theorem for consistent finite-dimensional distributions. [Translation](https://www.mathematik.com/Kolmogorov/)
6. Mihai Caragiu and Kaleb Swieringa, “On the alternating sum-of-divisors,” *JP Journal of Algebra, Number Theory and Applications* **63** (2024), no. 2, 97–110. [Paper](https://doi.org/10.17654/0972555524006)
7. Leonhard Euler, “Variae observationes circa series infinitas,” *Commentarii academiae scientiarum Petropolitanae* **9** (1744), 160–188, E72. [Original and English translation](https://scholarlycommons.pacific.edu/euler-works/72/)
