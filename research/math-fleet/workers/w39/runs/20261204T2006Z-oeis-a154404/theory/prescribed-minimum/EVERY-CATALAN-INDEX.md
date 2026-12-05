# Every positive Catalan index occurs as the least index infinitely often

For every integer \(m\ge1\) there are infinitely many integers \(n\) whose least Catalan index in a registered Hou–Zeng representation is **exactly \(m\)**. In particular, no fixed finite list of Catalan summands suffices, even when the assertion is restricted to integers that actually have a representation. This is a written proof. The universal assertion that every integer above four has a representation remains open.

The stronger form below retains a specified translate of the primes. Let \(S\) be a finite set of distinct integers and let \(h\) be an integer outside every \(F_s+c\) with \(s\ge2,\ c\in S\). Given \(\epsilon>0\) and any starting progression \(R_0\bmod M_0\) with \(\gcd(R_0-h,M_0)=1\), there is a refinement \(R\bmod M\) with \(\gcd(R-h,M)=1\) on which the following holds. Among primes \(p\) with \(p+h\equiv R\bmod M\), in every sufficiently high dyadic interval for \(p+h\), at least the fraction \(1-\epsilon\) give \(p+h\) outside all sums of an odd prime, \(F_s\), and \(c\in S\).

For the Catalan conclusion take \(S=\{C_1,\ldots,C_{m-1}\}\). Choose \(a\) large enough that both neighboring Fibonacci gaps at \(F_a\) exceed every \(C_m-C_j\) with \(j<m\). Then \(h=F_a+C_m\) is outside all the forbidden shifts. Every retained prime gives the registered witness \((p,a,m)\) and excludes the earlier rows. For \(m=1\) the excluded list is empty and the assertion is immediate. Indices here use \(F_2=1,F_3=2,\ldots\) and \(C_1=1,C_2=2,\ldots\).

## 1. Residues missed by the union of all forbidden shifts

For every sufficiently large prime \(q\), the set of residues of all \(F_s+c,\ c\in S\), misses at least \(\alpha q\) residues, with a fixed \(\alpha>0\) depending only on \(S\). In fact the number of residues \(x\) for which **all** the \(2|S|\) values \(5(x-c)^2\pm4\) are quadratic nonresidues is \(q/4^{|S|}+O_S(\sqrt q)\). The identity \(L_s^2-5F_s^2=4(-1)^s\) for the Lucas numbers shows why each such residue is missed.

Over the complex numbers the roots are \(c\pm2/\sqrt5\) and \(c\pm2i/\sqrt5\). Distinct integer translates preserve disjointness of the root sets, including the two signs in the real case since \(4/\sqrt5\) is irrational. Outside finitely many primes all polynomials are squarefree and pairwise coprime after reduction. Expand the product of \((1-\chi(f(x)))/2\) over the quadratics, omitting their \(O_S(1)\) zeros. Each nonconstant character product is the quadratic character of a squarefree polynomial of bounded degree, so Weil's complete character-sum estimate bounds its sum by \(O_S(\sqrt q)\). This proves the count. [Weil's character-sum estimate, Theorem 2.2](https://people.cs.uchicago.edu/~laci/reu02/paley.pdf#page=3)

## 2. Controlling the weights for prime pairs

Write \(P(q)\) for the least positive period of the pair \((F_s,F_{s+1})\bmod q\). A residue \(F_s=b\bmod q\) occurs at most four times per period. Indeed \(y=F_{s+1}\) satisfies \(y^2-by-b^2=(-1)^s\) by Cassini's identity, with at most two roots per parity, and each pair determines its unique state in the period. The sign on the right has no effect on the count.

For each \(c\in S\), define the nonzero integer \(d_c(s)=h-F_s-c\), and
\[
 w_c(s)=\prod_{\substack{q\mid d_c(s)\\q>2}}\left(1+\frac1{q-2}\right).
\]
These weights have finite limiting second moments. Truncating their defining product to primes up to \(Q\) approximates them in mean square as \(Q\to\infty\). Thus their means against any fixed periodic indicator exist. All means in this argument are ordinary means over consecutive Fibonacci indices \(s\ge2\).

Here are details of the truncation. For \(k=1,2\) let \(\beta_k(q)=(1+1/(q-2))^k-1\ll_k1/q\). Mertens' product bound gives \(\prod_{3\le\ell<q}(1+\beta_k(\ell))\ll_k(\log(2q))^{A_k}\) over primes for an absolute \(A_k\). For \(s\le Y\), \(\log(2+|d_c(s)|)\ll_{h,S}Y\). The sum of reciprocals of its prime divisors above \(Y^2\) is \(O_{h,S}(1/(Y\log Y))\), since each uses at least \(2\log Y\) of logarithmic size. Removing these primes from \(w_c^k\) costs \(o(1)\) uniformly, by the preceding polylogarithmic bound on the product up to \(Y^2\).

For \(Q<q\le Y^2\), telescope in the largest prime in the product. The contribution at \(q\) is bounded by
\[
 \frac{O_k((\log(2q))^{A_k})}{q}\,{\bf1}_{q\mid d_c(s)} .
\]
Its indicator averages at most \(4/P(q)+O(1/Y)\). The \(1/Y\) errors summed to \(Y^2\) tend to zero. The series \(\sum_q(\log(2q))^{A_k}/(qP(q))\) converges. To see this, the primes with \(P(q)\le V\) divide \(\prod_{1\le j\le V}F_j\); its logarithm is \(O(V^2)\). In a dyadic prime block \([Z,2Z]\) there are \(O(Z^{2/3}/\log Z)\) primes with \(P(q)\le(2Z)^{1/3}\). The reciprocal sum over those primes, even with a fixed power of \(\log Z\), is summable across the dyadic blocks. The other terms gain a factor \(q^{-1/3}\). This also proves divergence of the reciprocal sum over primes with \(P(q)>(\log q)^6\). Taking \(Q\to\infty\) proves the approximation for \(w_c^k\) in mean. Since \(w_c\ge w_{c,Q}\ge1\), one has \((w_c-w_{c,Q})^2\le w_c^2-w_{c,Q}^2\), giving the asserted mean-square approximation. The truncated functions are periodic.

## 3. A refinement preserving the prescribed prime translate

Adjoin 2 to the starting modulus if necessary, choosing the compatible residue for which \(R-h\) is odd. For a current allowed progression set
\[
 W_M=\sum_{c\in S}\mathbb E_s\!\left[w_c(s)\,{\bf1}_{\gcd(R-F_s-c,M)=1}\right],
 \qquad A_M=\frac M{\varphi(M)}W_M .
\]
For any \(\eta>0\) we can make \(A_M<\eta\) while preserving \(\gcd(R-h,M)=1\).

If the desired bound has not been reached, process fresh sufficiently large primes \(q\) with \(P(q)>(\log q)^6\) in increasing order, excluding the starting factors. Normalize the surviving weights in \(W_M\) and group them by \(F_s+c\bmod q\), obtaining a probability measure \(\mu_q\) on residues. These periodic restrictions retain their means by Section 2. On setting the new target residue to \(b\bmod q\), the Chinese remainder theorem and the coprimality indicator give the **exact** recurrence
\[
 A_{Mq}/A_M=\frac q{q-1}(1-\mu_q(b)).
\]
There is no assumption of independence between Fibonacci periods.

The residue \(h\bmod q\) must be avoided to preserve the prime translate. Its unnormalized weight is \(O_{h,S}(1/\sqrt{P(q)})\) by Cauchy–Schwarz, the bounded unconditional second moments, and the four-state bound above. While \(A_M\ge\eta\), Mertens' estimate gives \(W_M\gg_{M_0}\eta/\log q\), since every newly included prime is below \(q\). Thus \(\mu_q(h)\ll_{h,S,M_0}1/(\eta(\log q)^2)\), uniformly over all preceding choices. Start sufficiently far out that this is at most \(\alpha/2\), with \(\alpha\) from Section 1. The remaining mass at least \(1-\alpha/2\) is supported on at most \((1-\alpha)q\) residues. Selecting its largest atom gives \(b\ne h\) and \(\mu_q(b)\ge (1+\delta)/q\) for a fixed \(\delta>0\). Each step contracts \(A_M\) by a factor at most \(1-\delta/(q-1)\). The reciprocal sum of admissible primes diverges, so the stopping threshold is reached after finitely many steps. If \(W_M=0\) the desired conclusion is immediate.

## 4. Translating the weighted bound into actual primes

Fix the resulting \(M,R\) for the rest of the proof. In \(X/2\le n\le X,\ n\equiv R\bmod M\), the number with \(n-h\) prime is \(\sim X/(2\varphi(M)\log X)\) by the prime number theorem in fixed progressions. For each \(c\in S\), only \(s\le(\log X)/\log\phi+O_S(1)\) can give a positive summand \(n-F_s-c\), where \(\phi=(1+\sqrt5)/2\). For a nonunit residue \(R-F_s-c\bmod M\) a prime residual must be a prime divisor of \(M\), contributing \(O_M(1)\) possibilities per index. Their total is negligible.

For the remaining indices apply the uniform two-prime bound below to \(n-h\) and \(n-F_s-c\). Relative to all the prime translates under consideration, the upper density of the union of forbidden representations is at most
\[
 C_0\,\frac M{\varphi(M)}
 \sum_{c\in S}\mathbb E_s\!\left[w_c(s){\bf1}_{\gcd(R-F_s-c,M)=1}\right]
 =C_0 A_M ,
\]
where \(C_0\) is absolute. The conversion from the number of available indices introduces only the absolute constant \(1/\log\phi\). All limiting averages exist. Taking \(\eta<\epsilon/(2C_0)\) proves the claim in each sufficiently large dyadic window.

### Uniform sieve estimate used here

Write \(n=R+Mk\) and let \(k\) vary over an interval of length \(H\asymp X/M\). Let the two intercepts be units modulo \(M\) and their difference \(d\ne0\). For \(D=\lfloor\sqrt H\rfloor\), the Montgomery–Vaughan large-sieve inequality bounds the sifted set by \(O(H)/J(D)\), where \(J(D)\) sums over squarefree \(e\le D\) the products \(\prod_{q\mid e}\nu(q)/(q-\nu(q))\). Here \(\nu(q)\) is the number of excluded classes, zero for \(q\mid M\), one for \(q\nmid M,\ q\mid d\), and two otherwise. The prime 2 already divides \(M\).

For \(y=D^{1/8}\), restrict the Euler product to \(q\le y\). Normalizing its weights is equivalent to selecting each such \(q\) independently with probability \(\nu(q)/q\). The expected \(\log e\) is at most \(2\sum_{q\le y}(\log q)/q=2\log y+O(1)\). For large \(H\), at least half of the product mass has \(e\le D\) by Markov's inequality. Consequently the count is \(O(H)\prod_{q\le y}(1-\nu(q)/q)\), uniformly in the two intercepts. Prime values at most \(y\) cost \(O(y)\) additional integers per pair of forms and are negligible after summing over \(O_S(\log X)\) pairs. Comparison with \(\prod_{q\le y}(1-1/q)^2\) gives the upper bound
\[
 \ll \frac{H}{(\log H)^2}
 \left(\frac M{\varphi(M)}\right)^2
 \prod_{\substack{q\mid d\\q>2}}\left(1+\frac1{q-2}\right)+O(y).
\]
The constant is absolute. For \(q\nmid Md,\ q>2\), the ratio of the local factor to \((1-1/q)^2\) is at most one. For \(q\mid M\) the indicated squared totient factor restores the omitted sieve factor. For \(q\mid d,\ q\nmid M\), \(q/(q-1)\le(q-1)/(q-2)\) suffices. After \(M\) is fixed, \(\log H/\log X\to1\). These facts give the required normalization even for the very large modulus produced by Section 3. [Montgomery and Vaughan, *The large sieve*, Corollary 1, pp. 119–120](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2)
