# Recovering every random residue from a finite interval

For each prime \(p\le X\), choose \(b_p\bmod p\) independently and uniformly. The observed word on \(1,\dots,H\) records which sites avoid all the chosen classes. Write \(L=\log H\), \(J=\log L\), and \(K=\log J\).

**Theorem.** Given \(A>0\), there is a constant \(c_A>0\) such that, for all sufficiently large \(H\), if
\[
  X\le c_A\,\frac{H K}{L^2J},
\]
then with probability at least \(1-H^{-A}\), the following deterministic decoder recovers every \(b_p\) simultaneously. In each row \(p\), take the unique residue modulo \(p\) containing no observed survivor. Every competing phase fails to generate the same word on this event. The reciprocal bound \(X\sim 4H/L^2\) for typical ambiguity in TYPICAL-FIBER-AND-EXACT-DECODING.md leaves an iterated-logarithmic gap.

## A void estimate

Let \(h\) be an integer tending to infinity. On a translated interval of \(h\) consecutive integers let \(T_z\) count survivors of independently random classes through \(z\). There are absolute positive constants such that
\[
 \Pr(T_h<c_1 h\log\log h/\log^2h)
 \le \exp[-c_2\sqrt h\,(\log\log h)^2].
 \tag{1}
\]
In fact this inequality holds conditionally on any prescribed initial phase through \(u=\tfrac14\sqrt h\log h\).

Put \(a=h\log\log h/\log^2h\). By Theorem 1.2 of *A quadratic bound for Jacobsthal's function* (September 25, 2026 version), the initial stock at \(u\) is at least \(c_3 a\), uniformly in those prescribed classes. Indeed \(Y=\lfloor u^2/\log^2u\rfloor\sim h/4\), so its \(Y\)-site tested interval fits. Mertens' formula then gives \(\mathbb E(T_h\mid b_{p\le u})=T_u V(h)/V(u)\gg a\), where \(V(z)=\prod_{p\le z}(1-1/p)\).

For \(u<q\le h^{3/4}\), consider any fixed residue modulo \(q\). In its progression coordinates the \(h/q+O(1)\) sites have one fixed forbidden class at each prime up to \(h^{1/100}\), since \(q\) is coprime to all of them. The dimension-one upper sieve gives \(\ll h/(q\log h)\) remaining sites, uniformly. For instance, the usual Selberg upper bound at a fixed small power of the progression length suffices, with the unit CRT remainder for every squarefree divisor. For \(h^{3/4}<q\le h\) the trivial bound \(1+h/q\) suffices. On changing one prime class, the absolute change of the count is bounded by twice the corresponding bound. By the elementary upper bound for primes and dyadic summation, the sum of squared changes satisfies
\[
 \ll \frac{h^2}{\log^2h}\frac1{u\log u}
       +\sum_{h^{3/4}<q\le h}(1+h/q)^2
 \ll \frac{h^{3/2}}{\log^4 h}+h^{5/4}.
\]
Applying bounded differences to the independent rows above \(u\) proves (1).

For \(X\ge h\) there is a further uniform bound
\[
 \Pr(T_X=0)\le
 \exp[-c_2\sqrt h\,(\log\log h)^2]
 +\exp[-c_4 h\log\log h/(\log h\log X)].
 \tag{2}
\]
Condition on the actual survivors at \(h\). All later prime rows see these sites in distinct classes. The probability all \(t\) conditioned sites die is at most \((1-\theta)^t\), where \(\theta=V(X)/V(h)\gg\log h/\log X\). Here is an elementary proof with no independence assumption on the sites. Condition instead on one specified site surviving the later rows. Resample each row that had hit it uniformly among its other \(q-1\) classes, leaving all other rows intact. This cannot undo any previous hit on the other sites. The event that a designated subset of those other sites is entirely hit is thus at least as likely after this conditioning. Bayes' rule says the probability our specified site survives given that event is at least \(\theta\). Applying this successively gives the product upper bound. Use (1) to finish. For \(X<h\), \(\Pr(T_X=0)\) is bounded by the right side of (1) by adding the missing random prime rows through \(h\).

## Simultaneous decoding

Given \(p\le X\), condition on its actual phase \(b_p\), and choose any other class \(e\). The interval sites in this class have the form \(e+pj\) for \(h=\lfloor H/p\rfloor\) or \(\lceil H/p\rceil\) consecutive indices \(j\). Since \(q\ne p\), every other prime has an independent uniform class in \(j\). Adding one auxiliary independent \(p\)-class only increases the probability of a void, so the bound just proved applies verbatim. In particular, this handles small \(p\) which are missing from the quotient's actual old prime set.

At the allowed \(X\), all these \(h\) are at least \(C_A L^2J/K\), up to an immaterial unit rounding. The first exponent in (2) dominates \(L\) by a factor tending to infinity. The second exponent, when needed, is at least \(c_5 C_A L\). This follows at the minimum \(h\) from \(\log h\sim2J\) and \(\log\log h\sim K\), then by monotonicity of \(h\log\log h/\log h\); also \(\log X\le L\). Choose \(C_A\) so the second exponent exceeds \((A+4)L\). The sum over at most \(X^2\) prime/residue choices is at most \(H^{-A}\). The true class for each \(p\) is empty deterministically, proving the claim.

The analytic input is the cited interval survivor theorem, with the classical Selberg upper-bound sieve, Mertens' product estimate and McDiarmid's bounded-differences inequality. This is a paper argument. Independent review checked the quotient cutoff, squared influences and the last void exponent.

Primary source: https://mathcommunity.github.io/oai-math-revised/papers/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/paper.pdf, Theorem 1.2, equations (1.2)–(1.4).
