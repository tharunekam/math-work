# Jacobsthal gaps on sets of primes of sieve dimension less than one half

Write \(j(m)\) for the least length ensuring a number coprime to \(m\) in every interval of consecutive integers. Set \(k=\omega(m)\). For a set of primes \(P\), finite or infinite, put
\[
 V_P(z)=\prod_{p<z,\ p\in P}(1-1/p).
\]
Fix \(0\leq \kappa<1/2\) and \(A\geq1\). Assume the quantitative local product inequality
\[
 V_P(u)/V_P(v)\leq (\log v/\log u)^\kappa(1+A/\log u)
 \qquad(2\leq u\leq v). \tag{1}
\]
All implied constants below can depend on \(\kappa,A\). For a family of finite supports these two parameters must be uniform.

## The interval estimate

In an interval of \(y\) consecutive integers select at most one forbidden residue at each \(p\in P,\ p\leq y\). At least \(c_{\kappa,A}y V_P(y)\) sites survive, for sufficiently large \(y\), uniformly over all those selections. Omitting rows can only increase the survivor count. At arbitrary primes \(q>y\), every further row deletes at most one survivor.

To prove this, write \(L=\log y\). Fix a small \(0<\epsilon<1/4\) and first sieve to \(z=y^{1-\epsilon}\) at level \(D=y/L^3\). The Chinese remainder theorem gives one residue per squarefree divisor and discrepancy of magnitude at most one per divisor. Condition (1) implies the usual half-dimensional upper product condition, including for a subfamily with some prime weights zero. The half-dimensional lower sieve gives
\[
 S(z)\geq y V_P(z)\left(\tfrac12\sqrt{\log D/\log z-1}-O_A((\log D)^{-1/6})\right)-O(D).
\]
For fixed \(\epsilon\), the right side is at least \(c\sqrt\epsilon\,yV_P(y)\) once \(y\) is sufficiently large. The coefficient \(c>0\) may be chosen independently of \(\epsilon\), and (1) gives \(V_P(y)\gg_A L^{-\kappa}\). These are the standard semilinear sieve estimates of H. Iwaniec, with the quantitative formulation in J. B. Friedlander and H. Iwaniec, Appendix B, equations (B.1) and (B.2). The general sieve weights permit any prime set with the product bound. [Iwaniec, *The half dimensional sieve*](https://doi.org/10.4064/aa-29-1-69-95), [Friedlander and Iwaniec, *Hyperbolic prime number theorem*](https://doi.org/10.1007/s11511-009-0033-z), [general beta-sieve hypothesis and weights, §2.1](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3CCB969E058792C1803466AE0EF29136/S2050509423000336a.pdf).

For \(z\leq q\leq y\), the sites in a selected \(q\)-row form a progression with at most \(1+y/q\) elements. In the progression parameter each old prime \(p\ne q\) again excludes one class. Group these rows by \(H\leq y/q<2H\), for \(H=1,2,4,\ldots\leq y^\epsilon\). Their progression lengths are at most \(3H\). Sieve the parameter up to \(H^{1/4}\) with level \(H^{1/2}\); these primes all lie below \(z\). The upper half-dimensional sieve at \(s=2\), the same CRT discrepancy and (1) give an upper bound
\[
 C_A H V_P(H^{1/4})
 \ll_A H V_P(y)\big(L/\log(2H)\big)^\kappa .
\]
For bounded \(H\) the final bound also follows from (1) and the trivial count; for large \(H\) the \(O(\sqrt H)\) total discrepancy is absorbed. The constants are independent of \(\epsilon\). Chebyshev's upper bound gives at most \(C y/(H L)\) *primes of any kind* in this group, since \(\log(y/H)\geq(1-\epsilon)L\). Thus the total further loss is at most
\[
 C_A y V_P(y)L^{\kappa-1}
 \sum_{j\leq\epsilon L/\log 2}(1+j)^{-\kappa}
 \leq C'_{A,\kappa}(\epsilon^{1-\kappa}+L^{\kappa-1})yV_P(y).
\]
Choose \(\epsilon\) so small that \(C'\epsilon^{1-\kappa}<c\sqrt\epsilon/3\), then take \(y\) sufficiently large. The asserted positive fraction follows. The gain depends on using the actual local dimension for the short progression's product even while the lower bound uses the ambient half-dimensional sieve. The classical beta sieve still has sifting limit one for \(\kappa\leq1/2\). This proof uses the progression structure and the individual CRT discrepancy. [Ford, *Sieve methods*, §3.1](https://ford126.web.illinois.edu/sieve2023.pdf).

## A two-sided bound for each modulus

Take \(P=\{p:p\mid m\}\) satisfying (1). Since \(V_P(y)\geq\varphi(m)/m\), an interval of sufficiently large length \(C k m/\varphi(m)\) retains more than \(k\) sites after all rows of modulus at most its length. All larger divisors together remove at most \(k\). Hence
\[
 j(m)\asymp_{\kappa,A} \omega(m)\,m/\varphi(m). \tag{2}
\]
For the lower inequality, Erdős's Theorem I gives the stronger asymptotic coefficient \(1-O(\log\log k/\log k)\) for *every* modulus. Its proof pre-sieves the prime factors below \(k\) by averaging, then gives each remaining survivor its own unused prime by CRT. Erdős's Theorem II gives a stronger pointwise estimate for almost all positive integers. Here (1) specifies a deterministic collection on which the upper bound is uniform, including primorials in sparse classes. [Erdős, *On the integers relatively prime to n and on a number-theoretic function considered by Jacobsthal*, Theorems I and II](https://www.renyi.hu/~p_erdos/1962-12.pdf).

For fixed infinite \(P\) satisfying (1), let \(h_P(k)\) be the maximum of \(j(m)\) over moduli with exactly \(k\) distinct prime factors in \(P\). Every subfamily inherits (1). The primes below \(k\) contribute at most \(1/V_P(k)\) to \(m/\varphi(m)\), and at most \(k\) primes above that threshold contribute a bounded factor. Conversely one may choose every \(P\)-prime below \(k\), then fill to \(k\) distinct factors. Thus \(h_P(k)\asymp k/V_P(k)\). For \(K=\#\{p\in P:p\leq x\}\), the exact restricted primorial satisfies \(Y_P(x)+1\asymp K/V_P(x+)\), where the plus sign includes the prime at the cutoff. If \(V_P(x)\asymp(\log x)^{-\kappa}\) and \(K\asymp x/\log x\), this becomes
\[
 h_P(k)\asymp k(\log k)^\kappa,\qquad
 Y_P(x)\asymp x(\log x)^{\kappa-1}.
\]
A fixed reduced residue class modulo five gives \(\kappa=1/4\) by the prime number theorem in arithmetic progressions. More generally fixed unions of reduced residue classes of relative density below one half are examples.

These assertions also hold almost surely for a single infinite Bernoulli-\(\kappa\) thinning of all primes. Indeed the strong law applied in the enumeration of primes gives the counting density. On each dyadic tail, Kolmogorov's maximal inequality and \(\sum_{p\geq u}p^{-2}\ll 1/u\) bound the probability that a partial sum of \((\xi_p-\kappa)/p\) from \(u=2^j\) exceeds \(u^{-1/4}\) in absolute value by \(O(2^{-j/2})\). Borel–Cantelli and the ordinary quantitative Mertens formula give (1) with a finite realization-dependent constant, as well as the two-sided product order. Once this set has been drawn, (2) applies simultaneously to every finite subfamily and every CRT choice of residues.

## Half-dimensional endpoint

For \(\kappa=1/2\) satisfying (1), an endpoint bound from (B.2) is
\[
 j(m)\leq k\exp\{O_A((\log k)^{2/3})\}.
\]
In fact all divisors below \(z=k(\log k)^2\) need only belong to the given half-dimensional support. Let \(L=\log k\), \(y=k\exp(B L^{2/3})\), \(D=y/L^3\). Then \(\sqrt{\log D/\log z-1}\sim\sqrt{B}L^{-1/6}\). Choose \(B\) large compared to the squared error constant in (B.2). Since \(V_P(z)\gg_A L^{-1/2}\), the lower bound is \(\gg_A y L^{-2/3}\), including the CRT remainder. Every remaining prime in the modulus is at least \(z\), so all such rows cost at most \(k(y/z+1)=o(yL^{-2/3})\).

The comparison (2) *cannot* extend to all half-dimensional supports. Take the primes \(p\equiv3\pmod4\) up to \(x\). Every \(4j-1\) for \(1\leq j\leq x/4\) has a prime divisor \(p\equiv3\pmod4\) and that prime is below \(x\). Give \(p\) the class \(4^{-1}\pmod p\) on the position coordinate \(j\). This covers all the positions, so \(Y_P(x)\geq\lfloor x/4\rfloor\). The scale in (2) is \(\asymp x/\sqrt{\log x}\). This obstruction uses the classical construction of Richards, which ensures the stronger property of failure of representation as a sum of two squares by using prime powers. Erdős treated gaps for related sieved sequences in 1951. [Richards, *On the gaps between numbers which are sums of two squares*](https://doi.org/10.1016/0001-8708(82)90051-2), [Erdős, *Some problems and results in elementary number theory*](https://users.renyi.hu/~p_erdos/1951-13.pdf).

These are analytic deductions from published sieve theorems and a classical lower bound. The unrestricted prime family in Erdős 687(i) has dimension one and its asymptotic order remains open. In particular, the one-dimensional hypotheses in Ford, Konyagin, Maynard, Pomerance and Tao's *Long gaps in sieved sets* require the product to be of order one over the logarithm even when only a proportion of primes has nonempty sieving classes. [Their Definition 1 and Theorem 1](https://ems.press/content/serial-article-files/32526).
