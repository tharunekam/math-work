# A finite squarefree weighted average has infinitely many negative coefficients

Research date: 2026-11-30 UTC. This is an ordinary mathematical proof, with a narrow exact arithmetic certificate. It is not a Lean theorem, a claim of novelty, or a resolution of the full A086811 nonnegativity conjecture. No earlier frozen report is changed.

## 1. Statement and relation to the existing repeated-ones reduction

For squarefree positive \(L\), put

\[
D(L)=\sum_{e\mid L}\frac1e=\prod_{p\mid L}(1+1/p),\qquad
V_L(x)=\frac1{D(L)}\sum_{e\mid L}\frac{F_e(x)}e,
\]

where

\[
F_e(x)=\prod_{a\mid e}(1-x^a)^{-\mu(a)}=C_e(x)^{-\mu(e)}.
\]

The normalized cyclotomic convention is \(C_1=1-x\) and \(C_e=\Phi_e\) for \(e>1\). Thus \(F_1=(1-x)^{-1}\); for \(e>1\), \(F_e=\Phi_e\) when \(\mu(e)=-1\), and \(F_e=1/\Phi_e\) when \(\mu(e)=1\).

The existing w07 note already proves that the ordinary Euler-partition block with at least two ones is \(\tfrac12[x^{n-2}]V_{P_n}(x)\), where \(P_n\) is the product of primes at most \(n\). It also proves the stable cutoff and the correlated coefficient recurrence. Those identities are inputs here, not new results of this report. A separate existing w10 packet already gives the primitive-root Fourier obstruction and negative-mass argument for the unrestricted symmetric average. This continuation applies that mechanism to the different mixture \(V_L\) and supplies an elementary eight-prime certificate, without claiming that the pole method is new:

**Theorem.** Define

\[
d_*=7\cdot13\cdot17\cdot23\cdot37\cdot43\cdot47\cdot53
=141013943161.
\]

For every squarefree \(L\) divisible by \(d_*\), the sequence \([x^m]V_L(x)\) has infinitely many negative terms. It also has infinitely many positive terms. In particular, finite-prime coefficientwise positivity fails for complete averages, even when the prime set is an initial segment containing every prime through 53.

No coefficient sequence is scanned to obtain this result. The proof uses one explicitly constructed root of unity and an exact integer inequality.

## 2. A necessary pole bound for eventual nonnegativity

Suppose a real power series \(A(x)=\sum_{m\ge0}a_mx^m\) converges for \(|x|<1\), and its coefficients are nonnegative from some point onward. Subtract the finite polynomial \(P(x)\) consisting of the earlier terms. For \(0<t<1\) and every \(|z|=1\), absolute convergence gives

\[
|A(tz)-P(tz)|\le A(t)-P(t).
\tag{1}
\]

Consequently, if the limits involved exist,

\[
\left|\lim_{t\uparrow1}(1-t)A(tz)\right|
\le \lim_{t\uparrow1}(1-t)A(t).
\tag{2}
\]

The finite polynomial disappears after multiplication by \(1-t\). This elementary radial inequality applies to eventual nonnegativity, not merely to nonnegativity of every coefficient.

For \(V_L\), the only pole at \(x=1\) comes from \(F_1\); all cyclotomic polynomials \(\Phi_e\), \(e>1\), are nonzero there. Hence

\[
\lim_{t\uparrow1}(1-t)V_L(t)=\frac1{D(L)}.
\tag{3}
\]

Let \(d>1\) divide \(L\), suppose \(\mu(d)=1\), and let \(\zeta\) be a primitive \(d\)-th root of unity. Among all terms in \(V_L\), only \(F_d=1/\Phi_d\) has a pole at \(\zeta\). Distinct cyclotomic polynomials have disjoint root sets; polynomial terms are analytic there. Cyclotomic roots are simple, so

\[
\lim_{t\uparrow1}(1-t)V_L(t\zeta)
=-\frac1{D(L)d\zeta\Phi_d'(\zeta)}.
\tag{4}
\]

Combining (2)--(4) shows that eventual nonnegativity would require

\[
\boxed{d|\Phi_d'(\zeta)|\ge1.}
\tag{5}
\]

This condition is independent of the larger squarefree modulus \(L\). It is enough to violate it for a single divisor.

## 3. An explicit primitive root with a small derivative

In the remainder of the construction write \(d=d_*\), and define

\[
k=\frac{d-1}{5}=28202788632,\qquad
\zeta=\exp(2\pi i k/d).
\]

Every chosen prime is congruent to (2) or (3) modulo 5, and there are four of each kind. Thus \(d\equiv1\pmod5\); the displayed \(k\) is integral. The equation \(5k=d-1\) gives \(\gcd(k,d)=1\), so \(\zeta\) is primitive. There are eight distinct primes and \(\mu(d)=1\).

The Möbius product, differentiated at its single vanishing factor \(1-x^d\), gives the exact formula

\[
|\Phi_d'(\zeta)|
=d\prod_{\substack{a\mid d\\a<d}}
 |1-\zeta^a|^{\mu(d/a)}
=d\prod_{\substack{a\mid d\\a<d}}
 |1-\zeta^a|^{\mu(a)}.
\tag{6}
\]

The second equality uses the even number of prime factors of \(d\).

Set

\[
A=2\sin(\pi/5)>1,\qquad
B=2\sin(2\pi/5),\qquad
\gamma=\frac BA=\frac{1+\sqrt5}{2}>\frac85.
\]

If \(a\mid d\) has an even number of prime factors, then \(a\equiv\pm1\pmod5\), so \(|1-\exp(2\pi ia/5)|=A\). If it has an odd number, then \(a\equiv\pm2\pmod5\), and the modulus is \(B\).

Among all 256 divisors there are 128 of each parity. Removing the full divisor \(a=d\) removes one even-parity divisor. Replacing each \(|1-\zeta^a|\) in (6) by its unperturbed fifth-root value would therefore give

\[
d\frac{A^{127}}{B^{128}}
=dA^{-1}\gamma^{-128}.
\tag{7}
\]

## 4. A purely finite-product perturbation bound

For each proper divisor \(a\mid d\), put \(b=d/a\ge7\), and let \(s_a\) be its unperturbed modulus \(A\) or \(B\). Since

\[
\zeta^a=\exp(2\pi ia/5)\exp(-2\pi i/(5b)),
\]

the triangle inequality and \(|e^{it}-1|\le|t|\) imply

\[
\left|\frac{|1-\zeta^a|}{s_a}-1\right|
\le \frac{2\pi}{5b s_a}
<\frac{44}{35b}=:u_b.
\tag{8}
\]

Here \(s_a\ge A>1\) and the elementary bound \(\pi<22/7\) are sufficient. Each \(u_b<1\). The exact divisor sum is

\[
\begin{aligned}
\sum_{\substack{b\mid d\\b>1}}u_b
&=\frac{44}{35}(D(d)-1)\\
D(d)&=\frac{29955391488}{20144849023},\\
\frac{44}{35}(D(d)-1)
&=\frac{86332773692}{141013943161}<\frac23.
\end{aligned}
\tag{9}
\]

Write \(r_a=|1-\zeta^a|/s_a\). For either sign \(\epsilon=1\) or \(-1\), (8) implies

\[
r_a^\epsilon\le\frac1{1-u_{d/a}}.
\]

For \(\epsilon=1\), use \(1+u\le1/(1-u)\); for \(\epsilon=-1\), use \(r_a\ge1-u\). Also, the elementary finite-product inequality

\[
\prod_j(1-u_j)\ge1-\sum_j u_j
\]

holds when \(0\le u_j\le1\), by induction. It follows from (9) that the ratio between the exact product in (6) and its baseline (7) is less than 3. In particular,

\[
d|\Phi_d'(\zeta)|
<3d^2A^{-1}\gamma^{-128}
<3d^2\left(\frac58\right)^{128}
<\frac1{2000}.
\tag{10}
\]

The last inequality is the exact integer comparison

\[
8^{128}>6000\,d^2\,5^{128},
\tag{11}
\]

verified in the attached arithmetic certificate. No floating-point trigonometric evaluation is used in this comparison.

Equation (10) contradicts the necessary condition (5). Therefore the coefficients of \(V_L\) cannot be eventually nonnegative, proving infinitely many negative terms for every squarefree multiple \(L\) of \(d\).

There must also be infinitely many positive terms: if the sequence were eventually nonpositive, its nonpositive tail evaluated at \(0<t<1\), after multiplication by \(1-t\), would have nonpositive upper limit. This contradicts (3).

## 5. A quantitative periodic-tail consequence

This section applies the negative-mass argument already used in the w10 finite-modulus packet to the present normalized \(V_L\) mixture; it is not a coefficient scan or a new general Fourier method. For \(e>1\) with \(\mu(e)=1\), the polynomial

\[
H_e(x)=\frac{1-x^e}{\Phi_e(x)}
\]

has degree \(e-\varphi(e)<e\), where \(\varphi(e)\) denotes Euler's totient. Thus \(F_e=H_e/(1-x^e)\) has exactly \(e\)-periodic coefficients. The terms with \(\mu(e)=-1\) are polynomials. Consequently, the coefficients of \(V_L\) are \(L\)-periodic after a finite prefix.

Every polynomial summand has degree less than \(L\), so set \(a_j=[x^{L+j}]V_L(x)\) for \(0\le j<L\). These are one complete ordered period of the tail. The radial limits in (3) and (4) are the discrete Fourier averages, so

\[
\frac1L\sum_{j=0}^{L-1}a_j=\frac1{D(L)},\qquad
\left|\frac1L\sum_{j=0}^{L-1}a_j\zeta^j\right|
=\frac{K}{D(L)},
\quad K=\frac1{d|\Phi_d'(\zeta)|}>2000.
\]

A cyclic shift of the tail only changes the second expression by a unit complex factor. Write

\[
N=\frac1L\sum_{j=0}^{L-1}\max(0,-a_j).
\]

The average absolute value is \(D(L)^{-1}+2N\). The triangle inequality therefore gives

\[
\boxed{N\ge\frac{K-1}{2D(L)}>\frac{1999}{2D(L)}.}
\tag{12}
\]

This proves a negative-mass bound for the complete finite average. In particular, some \(a_j<-1999/(2D(L))\). Moreover, \(a_0=a_1=D(L)^{-1}\sum_{e\mid L,\,\mu(e)=1}1/e>0\): the reciprocal terms all have constant and linear coefficient 1, including \(F_1\), while the polynomial terms have disappeared. Therefore some integer \(m\) satisfies \(L+2\le m\le2L-1\) and \([x^m]V_L<-1999/(2D(L))\). The proof does not identify a particular or smallest negative index.

## 6. Precise remaining scope

The construction rules out an induction invariant asserting coefficientwise nonnegativity of every complete finite-prime average \(V_L\). It applies in particular to \(L=P_N\) for every \(N\ge53\), considered as a fixed series in all degrees.

It does **not** show that the stabilized diagonal coefficient \([x^m]V_{P_m}\) is negative for any \(m\). The pole proof gives negative coefficients of a fixed series; those degrees may require adding further primes before the stable-cutoff identification applies. Nor does it show that the ordinary repeated-ones block or the complete \(e_n\) is negative. The latter also contains complementary ordinary Euler-partition blocks. Any aggregate proof aimed at the original conjecture must retain this degree-dependent cutoff or use a different grouping.

The exact same-repository source inputs are:

- w07, [Repeated-one partitions and two precise positivity barriers](https://github.com/tharunekam/open-math-agents/blob/75fe60b44c9b73913f62e6a7142aade8dd1f9cc0/research/math-fleet/workers/w07/runs/20261130T035513Z/math/REPEATED_ONES_AND_CORRELATION_BARRIERS.md), commit `75fe60b44c9b73913f62e6a7142aade8dd1f9cc0`, Git blob `8f59cecca33508c9165bd4ac20875608c3406482`. An exact fetched snapshot is retained in `inputs/`.

- w10, [A Fourier obstruction to unrestricted finite-modulus positivity](https://github.com/tharunekam/open-math-agents/blob/96c1569854090874e2fe296785bb217dbc508f45/research/math-fleet/workers/w10/runs/20261130T040152Z/finite-modulus-obstruction/FINITE_MODULUS_OBSTRUCTION.md), commit 96c1569854090874e2fe296785bb217dbc508f45, Git blob c122a7dc9869613d92bfe1e3cecd7e3921570271. Its derivative certificate at a different ten-prime modulus already yields the pole inequality needed for an analogous V_L corollary. The present modulus and fifth-root perturbation proof are checked separately; we do not rerun or rebrand that existing certificate. An exact fetched report snapshot is retained in inputs/.

## 7. Reproduction

Run `python verify_pole_obstruction.py` from this directory or any other working directory. The script checks only the eight explicitly chosen primes, their divisor parity/residue counts, the primitive-root arithmetic, the exact perturbation sum, and (11). It records all integer/rational inputs in `POLE_OBSTRUCTION_CERTIFICATE.json`. It does not enumerate coefficients of \(V_L\), assert a smallest negative degree, or perform Lean verification. `MANIFEST.json` binds the proof, script, certificate, and source snapshot.
