> Scope extension, 2026-12-04: arbitrary powers of two are now covered by the norm-pushforward component; see two-adic-norm-weights.md and two-adic-prime-power-independent-review.md. The latter also accepts the product-palette inequality at every p^e, p>=5, for palettes with at most one full last-lift fiber. It does not establish the all-subset inequality for arbitrary higher powers. The review below is retained as the exact earlier argument.

# Independent review: prime squares, weighted transport, and mixed residue envelopes

Reviewer: /root/pr_audit, worker w32, run 20261204t184232z.
Review date: 2026-12-04.
Verdict: ACCEPTED AS ORDINARY MATHEMATICAL PROOFS, with the explicit scope recorded below.
Lean status: NOT VERIFIED BY THIS REVIEW. No theorem here gains a Lean checker receipt from this review.
No novelty claim or completion of Erdos661.erdos_661 is asserted.

Reviewed immutable source objects in tharunekam/math-work:

- Prime-square interpolation: f63897b4a02ef13c2dac9a780c3fa0e4f72f663b.
- Finite weighted transport and correlated CRT: 8d18149f31d94607312f84236d4c3a1f895c2e6f.
- Earlier arithmetic residue weights: 81e6d569a862a91e1de7237b1a06ebf76de097d0.

This review itself is authorized for Git-blob persistence only. No references, trees, commits, or control files were modified.

## 1. Core verdict

The interpolation proof establishes
\[
 |A||B|\le M^2|Q(A-B)|^2,\qquad Q(x,y)=xy,
\]
for every prime square \(M=p^2\) with \(p\ge5\), and every pair of masks \(A,B\subseteq(\mathbb Z/M\mathbb Z)^2\).

The finite transport argument correctly shows that an all-subset palette inequality is equivalent, with the same constant, to its weighted maximum-per-color version. It consequently tensorizes over arbitrary finite componentwise product maps. CRT therefore permits arbitrary correlations in masks and palettes when the component moduli are coprime and each has the required all-subset theorem.

The mixed split/inert corollary is also correct. A concrete currently justified scope is:

- \(M=SI\) is a fixed odd modulus.
- Every prime dividing \(S\) is \(1\bmod4\) and occurs to exponent one or two.
- Every prime dividing \(I\) is \(3\bmod4\), with arbitrary positive exponent.
- \(S=1\) or \(I=1\) is allowed.
- \(A,B\) are arbitrary masks modulo \(M\), with no independence hypothesis.

For the distinct-representable-integer residue measure \(\Omega_M\) defined in the earlier note and the squared-norm palette \(D\), the conclusion is
\[
 \boxed{\sqrt{|A||B|}\le M^2\Omega_M(D).}
\tag{1}
\]
Other split moduli can be included if their all-subset product theorem is separately established. Partial results applying only to certain palettes are not automatically all-subset inputs to the weighted theorem.

## 2. General character-matrix normalization

For \(V=(\mathbb Z/M\mathbb Z)^2\), define
\[
 H_t(x,y)=\exp(2\pi i\,tQ(x-y)/M).
\]
Set \(g=\gcd(t,M)\), including \(\gcd(0,M)=M\). After diagonal phase factors are removed, the row Gram matrix vanishes unless
\[
 x\equiv x'\pmod{M/g}
\]
coordinatewise. Each nonzero entry is \(M^2\). The equivalence classes have \(g^2\) points, so every nonzero block is \(M^2J_{g^2}\), with largest eigenvalue \(M^2g^2\). Thus
\[
 \|H_t\|=Mg.
\]
This includes the zero frequency: the all-ones matrix on \(M^2\) points has norm \(M^2\).

If \(P(z)=\sum_t\alpha_t e_M(tz)\) equals one on \(D\), the matrix \(P(Q(x-y))\) has norm at most
\[
 M\sum_t|\alpha_t|\gcd(t,M).
\]
Its sum on the rectangle \(A\times B\) is exactly \(|A||B|\). Applying the operator norm to the two indicator vectors proves the certificate
\[
 |A||B|\le M^2
 \left(\sum_t|\alpha_t|\gcd(t,M)\right)^2.
\tag{2}
\]
All powers of \(M\) and all counting-measure normalizations in the source note are correct.

## 3. Prime-square interpolation review

### Primitive kernel and Gram energy

For \(M=p^2\), the average over the \(\varphi=p(p-1)\) unit frequencies is
\[
 K(z)=\frac1\varphi\sum_{p\nmid t}e_M(tz).
\]
Subtracting the multiples-of-\(p\) frequencies from the full character sum yields exactly
\[
 K(0)=1,\quad
 K(z)=-1/(p-1)\ \ (p\mid z,\ z\ne0),\quad
 K(z)=0\ \ (p\nmid z).
\]

Let \(s_r\) be the number of palette elements in the class \(r\bmod p\). If every \(s_r<p\), set \(c_r=(p-1)/(p-s_r)\). Then
\[
 P(z)=\sum_{d\in D}c_{d\bmod p}K(z-d)
\]
equals one on \(D\): at a point in a fiber of size \(s\), its value is
\[
 c\left(1-\frac{s-1}{p-1}\right)=1.
\]

The Fourier coefficient energy is
\[
 \sum_t|\alpha_t|^2
 =\frac1\varphi\sum_r\frac{s_r(p-1)}{p-s_r}
 =\frac{\mathcal S}{\varphi}.
\]
Indeed, expanding the square contributes a factor \(\varphi^{-2}\), and the inner character sum contributes \(\varphi K\), leaving precisely \(\varphi^{-1}\). A fiber contributes
\[
 \frac{c^2}{\varphi}
 \left(s-\frac{s(s-1)}{p-1}\right)
 =\frac{s(p-1)}{\varphi(p-s)}.
\]
There is no additional factor of \(p\) or \(\varphi\).

Cauchy-Schwarz over the \(\varphi\) frequencies gives coefficient norm at most \(\sqrt{\mathcal S}\). Their gcd weights are all one, so (2) gives \(|A||B|\le M^2\mathcal S\). The two estimates
\[
 \mathcal S\le\frac{k(p-1)}{p-k}\le k^2\quad(1\le k\le p-1),
 \qquad
 \mathcal S\le k(p-1)\le k^2\quad(k\ge p-1)
\]
are valid. They cover every nonempty palette without a full residue fiber.

As a normalization check, the same construction at exponent one has a single fiber of size \(k<p\) and gives \(\mathcal S=k(p-1)/(p-k)\), reproducing the independently derived prime Parseval bound.

### Full fiber and one extra point

A full class \(r\bmod p\) alone is interpolated by \(e_p(z-r)\), whose frequency \(p\bmod p^2\) has weighted cost \(p=k\).

For a full class plus one point \(e\), its residue \(s\) differs from \(r\). Since \(p\) is prime, choose \(j\ne0\bmod p\) with \(j(s-r)=1\). The function
\[
 P_0(z)=\cos(2\pi j(z-r)/p)
\]
uses the distinct frequencies \(pj,-pj\), each with coefficient modulus \(1/2\) and gcd weight \(p\), so its weighted cost is exactly \(p\). It equals one on the full class and \(c=\cos(2\pi/p)\) at \(e\).

The primitive correction \((1-c)K(z-e)\) vanishes on the full class and supplies exactly the missing amount at \(e\). Its weighted cost is \(1-c\). For \(p\ge5\), \(0\le c\le1\), giving total cost at most \(p+1=k\).

No inverse of 2 in the residue ring is being used in this cosine calculation. The two frequencies are distinct because \(p\) is odd. The argument intentionally does not cover the exceptional \(p=3,\ k=4\) configuration; there \(c=-1/2\).

### Remaining sizes and endpoints

For \(M=p^2\),
\[
 G(M)=\sum_{t\ne0}\gcd(t,M)^2=p^3-p.
\]
If \(k\ge p+2\) and \(2k<M\), then
\[
 k(M-k)\ge(p+2)(M-p-2),
\]
since the difference is \((k-p-2)(M-k-p-2)\ge0\). The endpoint excess is exactly
\[
 (p+2)(p^2-p-2)-(p^3-p)=(p-4)(p+1)\ge0.
\]
Thus the previously established Parseval criterion applies.

For a proper palette with \(2k\ge M\), a missing value supplies a translation matching and \(a+b\le M^2\); AM-GM then gives the target. A full palette uses \(a,b\le M^2\). Empty masks are trivial. These cases exhaust all possibilities.

The conclusion for all \(p\ge5\) is therefore justified. The higher-power no-full-lift-fiber statement in the source is also valid as a partial statement; its local kernel calculation does not alone settle the other higher-power cases.

## 4. Weighted theorem and CRT review

Suppose a finite map \(\Phi:X\times Y\to C\) satisfies
\[
 |\Phi(A\times B)|\ge\kappa\sqrt{|A||B|}
\]
for every pair of subsets, where \(\kappa>0\). For nonnegative \(f,g\), put
\[
 h(c)=\max(\{f(x)g(y):\Phi(x,y)=c\}\cup\{0\}).
\]
Define the strict survival counts
\[
 F(s)=|\{x:f(x)^2>s\}|,\quad
 G(r)=|\{y:g(y)^2>r\}|,\quad
 H(t)=|\{c:h(c)>t\}|.
\]
The inclusion of level-set colors proves
\[
 H(\sqrt{sr})\ge\kappa\sqrt{F(s)G(r)}.
\]

The logarithmic substitution in the source has exactly the correct factors:
\[
 f_1(u)=e^uF(e^u),\quad
 g_1(v)=e^vG(e^v),\quad
 h_1(w)=\kappa^{-1}e^wH(e^w).
\]
It gives
\[
 h_1((u+v)/2)\ge\sqrt{f_1(u)g_1(v)}
\]
and
\[
 \int f_1=\sum_x f(x)^2,\quad
 \int g_1=\sum_y g(y)^2,\quad
 \int h_1=\kappa^{-1}\sum_c h(c).
\]
The functions are measurable and integrable; their negative-infinity tails are bounded multiples of the exponential and their upper supports are bounded. The standard Prékopa-Leindler theorem gives
\[
 \sum_c h(c)\ge\kappa\|f\|_2\|g\|_2.
\tag{3}
\]
It requires no log-concavity assumption.

The separate finite transport proof also checks out. After normalization, the cumulative functions are strictly increasing on their full support intervals. The inverse cumulative transport is piecewise affine with
\(T'=F/G(T)>0\) away from finitely many breakpoints. For \(z(s)=\sqrt{sT(s)}\),
\[
 z'(s)=\frac{T(s)+sT'(s)}{2\sqrt{sT(s)}}\ge\sqrt{T'(s)}.
\]
It is linear near zero and piecewise smooth elsewhere, so the stated change of variables is justified. Multiplying the level-set inequality by this Jacobian gives \(H(z(s))z'(s)\ge\kappa F(s)\). The endpoint and zero-norm cases are all addressed correctly.

For product maps, the fiber choice \(f(x)=\sqrt{|A_x|}\), \(g(y)=\sqrt{|B_y|}\) has squared norms \(|A|,|B|\). The second factor gives
\[
 \kappa_2 f(x)g(y)\le|D_{\Phi_1(x,y)}|.
\]
Using (3) for the first factor proves
\[
 |D|\ge\kappa_1\kappa_2\sqrt{|A||B|}.
\]
No independence of \(A,B,D\) is required. CRT supplies the componentwise map only for coprime moduli; the source correctly does not factor a repeated prime by CRT.

## 5. Arithmetic residue normalization

The measure here counts each positive represented integer once. It is not the uniform vector norm-pushforward at split primes.

Gorodetsky, Section 1A, directly records the unconditional fixed-modulus progression asymptotic and Landau asymptotic. For odd \(m\) and \((c,m)=1\), their ratio is
\[
 \frac1m\prod_{\substack{q\mid m\\q\equiv3\pmod4}}(1+1/q).
\]
The later GRH-dependent bias theorem is not used.

For a split prime \(p\equiv1\bmod4\), multiplication and division by powers of \(p\) preserve representability. Modulo \(p^2\):

- A unit class has weight \(1/p^2\) from the progression formula.
- A nonzero class \(pc\bmod p^2\) has count \(S(X/p;p,c)\), giving weight \(p^{-1}p^{-1}=p^{-2}\).
- The zero class has count \(S(X/p^2)\), also giving weight \(p^{-2}\).

Thus every split-square residue has weight \(1/p^2\). The same valuation argument gives \(1/p^e\) at any fixed split prime power, but the combinatorial input still limits which exponents can be used in (1).

For the inert component, this review accepts and rechecks exactly the prior note's odd-prime-power weights. For \(q\equiv3\bmod4\), a nonzero residue modulo \(q^e\) of odd valuation has weight zero; one of even valuation has weight \((q+1)/q^{e+1}\); zero has weight \(q^{-2\lceil e/2\rceil}\). Anisotropy and nonsingular lifting give precisely these same uniform-vector norm-pushforward weights.

Removing the required valuation factors and applying the odd unit-class formula proves multiplication of these local arithmetic weights under CRT, also for nonunit classes. Therefore, for every palette \(D\subseteq\mathbb Z/S\times\mathbb Z/I\),
\[
 \Omega_{SI}(D)=\frac1S\sum_{d\bmod S}\mu_I(D_d),
\tag{4}
\]
where \(\mu_I(E)=|Q_I^{-1}(E)|/I^2\). This is a property of the residue measure, not an assumption that the point masks or their palette are product sets.

## 6. Mixed split/inert inequality

Apply split coordinates on the \(S\)-component, so its norm becomes the product form. At a split prime square, a root of \(-1\bmod p\) lifts to one modulo \(p^2\): replace \(r_0\) by \(r_0+pt\) and solve the resulting linear congruence using \(2r_0\ne0\bmod p\). CRT combines these roots, and the split-coordinate determinant is a unit. Thus this change preserves all fiber cardinalities.

For each split point \(x\), let \(A_x\) be the inert fiber, and similarly \(B_y\). If both fibers are nonempty and their split product difference is \(d\), fix a point in \(B_y\). Translation injects \(A_x\) into \(Q_I^{-1}(D_d)\). Interchanging the fibers gives
\[
 |A_x|,\ |B_y|\le I^2\mu_I(D_d),
\quad
 \sqrt{|A_x||B_y|}\le I^2\mu_I(D_d).
\]
If either fiber is empty, the latter inequality is immediate.

Set \(f(x)=\sqrt{|A_x|}\), \(g(y)=\sqrt{|B_y|}\). Applying the established weighted split theorem \(W_S\) yields
\[
 \sqrt{|A||B|}
 \le S\sum_d\max_{Q_S(x-y)=d}f(x)g(y)
 \le SI^2\sum_d\mu_I(D_d).
\]
By (4), the last expression is exactly
\[
 (SI)^2\Omega_{SI}(D),
\]
proving (1). All normalization factors are correct.

## 7. Scope, supersessions, and sources

The statements accepted here are ordinary finite and analytic deductions. The analytic interpretation is for each fixed odd modulus; no uniform error estimate for \(M=M(X)\) is supplied. No 2-adic weight or norm assertion is included. A lower bound for a residue-class counting envelope is not a lower bound for the actual real distance set.

The last sentence of the prime-square source, which says that the weighted inequality remains unproved, is historically superseded by the later transport note. Likewise, the earlier weight note's restrictions to independent mixed masks are superseded within the scope of (1). These are documentation updates, not mathematical defects in the reviewed arguments.

Primary antecedents independently read during this review:

1. Keith M. Ball and Károly J. Böröczky, Stability of the Prékopa-Leindler inequality, Theorem 1.1, p.1. It states the midpoint integral inequality without log-concavity:
https://www.renyi.hu/~carlos/prekopaleindler.pdf

2. Nathael Gozlan, Cyril Roberto, Paul-Marie Samson and Prasad Tetali, Transport proofs of some discrete variants of the Prékopa-Leindler inequality, Theorem 1 and the one-dimensional transport proof:
https://tetali.math.gatech.edu/PUBLIS/PL-Transp-GRST.pdf

3. Ofir Gorodetsky, Sums of two squares are strongly biased towards quadratic residues, arXiv:2111.12662v4, Section 1A, p.1. This directly provides the fixed-modulus arithmetic input used above:
https://arxiv.org/pdf/2111.12662

The finite kernel, transport reduction, CRT calculation, and mixed-envelope normalization were checked directly. Their acceptance does not assert that they are new results.
