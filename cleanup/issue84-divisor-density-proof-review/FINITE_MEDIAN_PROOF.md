# A finite-residue proof of the median assertion for A071324

For a positive integer \(n\), let \(1=d_1<\cdots<d_k=n\) be its divisors. Let \(\chi(n)\) be their alternating sum in decreasing order, starting with \(+n\), and put \(A(n)=\chi(n)/n\). The involution \(d\mapsto n/d\) gives

\[
A(n)=\sum_{j=1}^k \frac{(-1)^{j-1}}{d_j}.
\]

**Theorem.** For every real \(t\), the set of positive integers \(n\) for which \(A(n)>t\) has a natural density \(H(t)\). The function \(H\) is continuous. In particular, some \(m\in[1/2,1]\) satisfies \(H(m)=1/2\).

The last assertion answers the question recorded by Shreyansh Jaiswal on April 16, 2025. The proof uses divisibility classes of positive integers and elementary estimates for primes. [OEIS A071324](https://oeis.org/A071324)

## 1. Periodic approximations to a level

For positive integers \(X\), set \(d_X(E)=X^{-1}\#(E\cap\{1,\ldots,X\})\). Write \(\overline d(E)=\limsup_{X\to\infty}d_X(E)\), and \(d(E)\) for the limit when it exists. A periodic set has density equal to the proportion of its residues in one period.

For an integer \(Y\ge2\), truncate the sum for \(A(n)\) to those \(d_j\le Y\), calling the result \(A_Y(n)\). It depends only on \(n\) modulo \(\operatorname{lcm}(1,\ldots,Y)\). The first omitted term has absolute value less than \(1/Y\), and the subsequent terms alternate with decreasing absolute values. Consequently

\[
|A_Y(n)-A(n)|\le1/Y\qquad(n\ge1).
\tag{1}
\]

Fix \(t\in\mathbb R\), and let \(U_\varepsilon=\{n\ge1:|A(n)-t|<\varepsilon\}\) for \(\varepsilon>0\). Define

\[
\eta=\inf_{\varepsilon>0}\overline d(U_\varepsilon),\qquad
B_Y=\{n\ge1:|A_Y(n)-t|\le2/Y\}.
\]

Here \(B_Y\) is periodic. By (1), \(U_{1/Y}\subseteq B_Y\subseteq U_{4/Y}\). Therefore

\[
\eta\le d(B_Y)\le\overline d(U_{4/Y}),\qquad
\lim_{Y\to\infty}d(B_Y)=\eta.
\tag{2}
\]

The limit follows because the open bands \(U_\varepsilon\) increase with \(\varepsilon\). We will show that \(\eta=0\).

## 2. A finite collection of divisibility classes

For \(n\ge1\) define \(S_Y(n)=\prod_{p\le Y}p^{v_p(n)}\), where the product is over primes and \(v_p(n)\) is the exponent of \(p\) in \(n\). We need the uniform estimate

\[
\frac1X\sum_{n\le X}\log S_Y(n)\le4\log Y.
\tag{3}
\]

Indeed, the left side is at most \(\sum_{p\le Y}\log(p)/(p-1)\) by expanding each valuation into the indicators of \(p^j\mid n\) and using \(\lfloor X/p^j\rfloor/X\le p^{-j}\). Also, for every integer \(N\ge2\),

\[
\frac N2\sum_{p\le N}\frac{\log p}{p}
\le\sum_{p\le N}\lfloor N/p\rfloor\log p
=\sum_{n\le N}\sum_{p\mid n}\log p
\le N\log N.
\tag{4}
\]

Since \(1/(p-1)\le2/p\), (4) at \(N=Y\) proves (3).

Suppose \(\eta>0\). Fix an integer \(C\ge1\) with \(4/C<\eta/2\), before choosing \(Y\). By (3), for every \(X,Y\),

\[
d_X\{n:S_Y(n)>Y^C\}\le4/C.
\tag{5}
\]

For each admissible integer \(S\le Y^C\) made up of primes at most \(Y\), its class \(L_S=\{n:S_Y(n)=S\}\) is periodic. For each prime \(p\le Y\), writing \(e=v_p(S)\), the conditions are \(p^e\mid n\) and \(p^{e+1}\nmid n\). Thus a period is \(\prod_{p\le Y}p^{v_p(S)+1}\). All integers of \(L_S\) have the same divisors up through \(Y\), so either \(L_S\subseteq B_Y\) or \(L_S\cap B_Y=\varnothing\). There are only finitely many such classes. Their union inside \(B_Y\), denoted \(G_Y\), satisfies

\[
d(G_Y)\ge d(B_Y)-4/C\ge\eta-4/C>\eta/2 .
\tag{6}
\]

## 3. Removing a fixed proportion from the band

Fix \(Y\) and put \(U=Y^{C+1}\). Let \(V\) be the first integer such that \(\sum_{U<p\le V}1/p\ge1/2\). It exists by Euler's divergence of \(\sum_p1/p\); the sum at \(V\) is at most \(1\). For completeness, the divergence follows from \(\sum_{n\le N}1/n\le\prod_{p\le N}(1-1/p)^{-1}\le\exp(2\sum_{p\le N}1/p)\). Put \(Z=32V\). [Euler, *Variae observationes circa series infinitas*](https://scholarlycommons.pacific.edu/euler-works/72/)

Two periodic conditions on the prime factors of \(n\) between \(Y\) and \(Z\) will be used.

1. \(J_0\) requires that none of the primes in \((Y,Z]\) divide \(n\).
2. \(J_1\) requires that exactly one such prime divide \(n\). That prime lies in \((U,V]\) and its valuation is \(1\).

Write \(h_0=\prod_{Y<p\le Z}(1-1/p)\). By the Chinese remainder theorem, inside every \(L_S\) the relative densities of \(J_0\) and \(J_1\) are \(h_0\) and \(h_0\sum_{U<p\le V}1/p\), respectively. For the second formula, sum the disjoint alternatives for the prime \(p\). Its proportion of residues having valuation one is \((1-1/p)/p\), so allowing that value in place of valuation zero multiplies the proportion by \(1/p\). The moduli involved in \(J_0,J_1\) are coprime to the period of \(L_S\).

Both relative densities are at least a positive constant \(c(C)\) independent of \(Y\). To see this, (4) gives \(\sum_{Y<p\le U}1/p\le 2\log U/\log Y=2(C+1)\). The sum on \((U,V]\) is at most \(1\), and \(\sum_{V<p\le Z}1/p\le\sum_{V<j\le Z}1/j\le\log32\). Thus \(h_0\ge e^{-2M}\) for \(M=2(C+1)+1+\log32\), using \(\log(1-u)\ge-2u\) for \(0\le u\le1/2\). We may take \(c(C)=e^{-2M}/2\).

For \(n\in L_S\cap J_0\), its divisors up through \(Z\) are exactly those of \(S\) up through \(Z\). On \(L_S\cap J_1\) they are those of \(Sp\) up through \(Z\), where \(p\) is the selected prime. Other prime factors of \(n\) exceed \(Z\). Applying (1) at \(Z\) to both integers gives

\[
|A(n)-A(S)|\le 2/Z \quad\text{on }L_S\cap J_0,\qquad
|A(n)-A(Sp)|\le 2/Z \quad\text{on }L_S\cap J_1.
\tag{7}
\]

This uses only agreement up through \(Z\), even if \(Sp>Z\).

For \(S\le Y^C\) and \(p\in(U,V]\), one has \(p>S\). The divisors of \(Sp\) split into the divisors of \(S\) followed by those same divisors multiplied by \(p\). Writing \(\tau(S)\) for their number in the first block gives

\[
A(Sp)-A(S)=(-1)^{\tau(S)}A(S)/p.
\]

If \(S>1\) and \(q\) is its least prime divisor, the first two terms of the alternating reciprocal sum give \(A(S)\ge1-1/q\ge1/2\). Also \(A(1)=1\). Hence \(|A(Sp)-A(S)|\ge g\) with \(g=1/(2V)\), and the error \(2/Z\) in (7) equals \(g/8\).

For each \(L_S\) in \(G_Y\), select \(J_0\) if \(|A(S)-t|\ge g/2\), and select \(J_1\) otherwise. In the second case every permissible \(p\) satisfies \(|A(Sp)-t|>g/2\). In either case every \(n\) in the selected intersection obeys \(|A(n)-t|\ge3g/8\).

Let \(E_Y\) be the disjoint union of these selected intersections. It is a periodic subset of \(B_Y\), and (6) gives

\[
d(E_Y)\ge c(C)\,d(G_Y)>c(C)\eta/2.
\]

For this fixed \(Y\), take \(\varepsilon_Y=\min\{1/Y,g/4\}>0\). Then \(U_{\varepsilon_Y}\subseteq B_Y\setminus E_Y\), including when either comparison defining \(B_Y\) or the selected alternative is an equality. Therefore

\[
\eta\le\overline d(U_{\varepsilon_Y})
\le d(B_Y)-d(E_Y)
\le d(B_Y)-c(C)\eta/2 .
\]

This holds for every integer \(Y\ge2\), with \(C\) and \(c(C)>0\) already fixed. Letting \(Y\) grow contradicts (2). Thus for every \(t\), the upper density of \(U_\varepsilon\) tends to zero as \(\varepsilon\downarrow0\).

## 4. Existence of the density and the median

For fixed \(t\), the periodic set \(\{n:A_Y(n)>t\}\) differs from \(H_t=\{n:A(n)>t\}\) only in \(U_{2/Y}\), by (1). The difference between the upper and lower densities of \(H_t\) is therefore at most \(2\overline d(U_{2/Y})\). Letting \(Y\) grow proves existence of \(H(t)=d(H_t)\).

If \(|u-t|<\varepsilon\), then \(H_u\mathbin{\triangle}H_t\subseteq U_{2\varepsilon}\), using the bands centered at \(t\). Consequently \(|H(u)-H(t)|\le\overline d(U_{2\varepsilon})\). The preceding conclusion shows that \(H\) is continuous. Finally \(1/2\le A(n)\le1\) for every \(n\), and the set with \(A(n)=1/2\) has upper density zero. Hence \(H(1/2)=1\) and \(H(1)=0\). The intermediate value theorem supplies \(m\in[1/2,1]\) with \(H(m)=1/2\).
