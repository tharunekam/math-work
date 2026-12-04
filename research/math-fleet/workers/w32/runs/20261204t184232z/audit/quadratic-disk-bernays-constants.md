# Imaginary quadratic full disk windows: principal norms and the distance constant

Research record for Erdos661, worker w32, 2026-12-04.
Status: ordinary mathematics and primary-source review; not a Lean proof of Erdos661.
The fixed-discriminant calculations below are complete. The additional diagonal argument is
an explicit deduction from the stated uniform theorems. An independent agent checked the
Theorem5 uniformity and the two logarithmic transitions; the remaining calculations are
written out below. No novelty or formal-checker claim is made.

## 1. Answer and exact scope

Varying an imaginary quadratic field cannot make the fixed-field leading distance
constant of a full lattice disk tend to zero. After the covolume is included, that
constant is minimized by the hexagonal lattice. Along fundamental discriminants
whose absolute values grow, it actually tends to infinity.

Here a full disk means every point of the embedded maximal order in a Euclidean disk.
The actual pairwise palette of that set is counted, rather than only an ambient norm
envelope. Section6.3 also gives an exact balanced, disjoint bipartite variant: the positive
and negative imaginary halves of the disk. Two separated full disks, different lattice
cosets, sparse subsets, and arbitrary bipartite configurations remain outside the result.

The local periodic-mask theorem and the continuous norm-image volume inequality are
not used to justify the principal-form constant in this note.

## 2. Arithmetic normalization

Let Delta < 0 be a fundamental discriminant, d = |Delta|, and
K = Q(sqrt(Delta)). Use the usual complex embedding and the maximal order Lambda = O_K.

In the basis 1, omega, the principal norm form is

\[
q_\Delta(x,y)=
\begin{cases}
x^2+(d/4)y^2,&\Delta\equiv0\pmod4,\\
x^2+xy+((d+1)/4)y^2,&\Delta\equiv1\pmod4.
\end{cases}
\]

Thus q_Delta(x,y) is exactly the squared Euclidean length of x+y*omega, with no
additional scalar. The lattice covolume is

\[
v_\Delta=\sqrt d/2.
\]

Put

\[
B_\Delta(X)=\#\{m\in\mathbb Z_{>0}:m\le X,\ m=q_\Delta(x,y)
\text{ for some }x,y\in\mathbb Z\}.
\]

This counts distinct integers, not representations and not ideals.

Write chi = (Delta / ·), g = 2^(omega(d)-1), and

\[
P_\Delta=\prod_{\chi(p)=-1}(1-p^{-2})^{-1}.
\]

Bernays' theorem and the explicit fundamental-discriminant formula give

\[
B_\Delta(X)\sim C_\Delta\frac{X}{\sqrt{\log X}},
\qquad
C_\Delta=\frac1g
 \left(\frac d{\varphi(d)}\frac{L(1,\chi)}{\pi}P_\Delta\right)^{1/2}.
\tag{1}
\]

This is the constant for an individual primitive form, including the principal form.
The denominator is the number of genera g, not the class number h. See
Brink--Moree--Osburn, Section 2, formula (4), and the discussion of principal forms
and genera on the following pages. [BMO]

For comparison, the ideal-norm indicator has Euler product

\[
F(s)=
 \prod_{\chi(p)=1}(1-p^{-s})^{-1}
 \prod_{\chi(p)=-1}(1-p^{-2s})^{-1}
 \prod_{p\mid d}(1-p^{-s})^{-1},
\]

so direct multiplication gives

\[
F(s)^2=\zeta(s)L(s,\chi)
 \prod_{\chi(p)=-1}(1-p^{-2s})^{-1}
 \prod_{p\mid d}(1-p^{-s})^{-1}.
\tag{2}
\]

Its leading constant is g*C_Delta. Equation (2) alone does not give the principal
element count: the passage from ideals to individual forms is the genus/Bernays
input in (1). In general the indicator of representation by the principal form is
not obtained by treating each split prime independently as principal.

## 3. Why the covolume reverses the tempting conclusion

Define the scale-invariant lattice population constant

\[
E_\Delta=v_\Delta C_\Delta=\frac{\sqrt d}{2}C_\Delta.
\tag{3}
\]

Scaling Lambda by a positive real lambda multiplies its covolume by lambda^2
and divides its squared-length counting constant by lambda^2. Hence (3) is
unchanged by scaling.

The class-number formula is

\[
L(1,\chi)=\frac{2\pi h}{w\sqrt d},
\]

where w is the number of roots of unity (6 for Delta=-3, 4 for Delta=-4, and 2
otherwise). The genus group is a quotient of the class group, so h >= g. Substitution
into (1)--(3) gives the exact identity

\[
E_\Delta^2
 = \frac{d^{3/2}h}{2wg^2\varphi(d)}P_\Delta
 \ge \frac{\sqrt d}{2wg}
 \ge \frac{\sqrt d}{12g}.
\tag{4}
\]

The class-number identity is also stated in [BMO]; the genus and class-group facts
and a related lower-bound argument appear in [MO], Section 5.

No ineffective lower bound for L(1,chi) is needed for (4). For every epsilon>0,
the elementary prime-factor estimate

\[
2^{\omega(d)}\le C_\epsilon d^\epsilon
\]

follows by separating the finitely many primes with p^epsilon<2. Consequently

\[
E_\Delta\ge c_\epsilon d^{1/4-\epsilon/2}\longrightarrow\infty
\quad(d\longrightarrow\infty).
\tag{5}
\]

This already excludes a sequence of diminishing leading constants.

There is also a sharp existing result: Moree--Osburn Theorem 1 proves that among
all planar lattices normalized to covolume one, the hexagonal lattice uniquely
minimizes the population constant. Its value is

\[
E_{\rm hex}
=2^{-3/2}3^{1/4}
 \prod_{p\equiv2\ (3)}(1-p^{-2})^{-1/2}
=0.553311775832479\ldots.
\tag{6}
\]

Their theorem also gives finiteness of bounded sublevel sets up to homothety. [MO]

## 4. Actual distances in a full disk

Let S_R = Lambda intersect B(c,R), for any fixed disk center c, and let n_R=|S_R|.
Choose a centered fundamental cell of Lambda contained in a disk of radius rho.
It gives a nearest-lattice-point bound of rho and, by its translates,

\[
\frac{\pi(R-\rho)^2}{v_\Delta}
 \le n_R\le
\frac{\pi(R+\rho)^2}{v_\Delta}
\quad(R\ge\rho).
\tag{7}
\]

Every difference of two points of S_R has length at most 2R.

Conversely, take any lattice vector v with |v| <= 2(R-rho). Choose a lattice point
a within rho of c+v/2, and put b=a-v. Then a,b lie in S_R and a-b=v. Therefore,
writing Dist(S_R) for the number of distinct positive pairwise distances,

\[
B_\Delta(4(R-\rho)^2)
 \le \operatorname{Dist}(S_R)
 \le B_\Delta(4R^2).
\tag{8}
\]

The square root is injective on nonnegative numbers, so counting squared distances
and distances gives the same answer. A possible zero distance changes the count
by at most one.

For fixed Delta, equations (1), (7), and (8) prove

\[
\operatorname{Dist}(S_R)
 \sim \frac{4E_\Delta}{\pi}\,
       \frac{n_R}{\sqrt{\log n_R}}.
\tag{9}
\]

This is an actual-distance asymptotic. The interior realization in (8), rather
than an upper envelope alone, is what makes (9) valid.

The smallest possible fixed-lattice disk coefficient is consequently

\[
\frac4\pi E_{\rm hex}=0.70449843355755\ldots.
\]

For the square lattice it is

\[
\frac4\pi C_{-4}=0.973039776771782\ldots.
\]

For a centered disk and distances pinned only at its center, the coefficient is
E_Delta/pi instead; the factor four in (9) comes from the full difference disk.
These two counting problems must not be conflated.

## 5. What fixed-field asymptotics do and do not imply

Equation (9) first holds with Delta fixed and R tending to infinity. A diagonal
choice Delta=Delta(R) cannot be handled merely by substituting Delta(R) into a
fixed-field error term.

The distinction is real. Blomer--Granville explain that Bernays' main term need
not describe counts at scales with d>(log X)^(1+epsilon). Their Theorem 2 has a
different principal-form asymptotic in the range
(log X)^(2+epsilon)<=d=o(X): because the principal form has their parameters
a=u=1, its count is asymptotic to pi*X/(2*sqrt(d)). Their Theorems 5 and 6 give
uniform logarithmic-exponent estimates and a Bernays-comparable lower bound in
the deep small-class-group range, respectively. [BG, introduction and Theorems 2,5,6]

Thus the fixed leading coefficient conclusion is unconditional, but its direct
extension to diagonal windows requires a separate argument. The next section
supplies such an argument using the precise uniform inputs, rather than assuming
uniform Bernays asymptotics.

## 6. Derived diagonal obstruction for maximal-order full disks

This is an ordinary deduction from [BG], not a new cited theorem and not a Lean
formalization. It has been separated so that the uniform hypotheses can be audited.

### 6.1 A uniform norm-count consequence

Claim: for fundamental negative discriminants Delta with d=|Delta| tending to infinity,
and X tending to infinity with d=o(X),

\[
\frac{B_\Delta(X)}{X/(\sqrt d\sqrt{\log X})}\longrightarrow\infty.
\tag{10}
\]

Use three ranges.

**Small discriminants: d <= (log X)^(1/8).**
Put ell=L(1,chi)*phi(d)/d and define the parameter kappa by
h/g=(ell*log X)^(kappa*log 2), as in [BG, Theorem 6].
The elementary bounds h <= C*sqrt(d)*log d, h>=1, w<=6, and phi(d)>=1 give

\[
\ell\ge c\,d^{-3/2},\qquad
\kappa\le\frac{1}{13\log2}+o(1)<\frac14.
\]

Indeed the numerator log(h/g) is at most (1/16+o(1))*loglog X,
and log(ell*log X) is at least (13/16+o(1))*loglog X.
For large d the lower bound in [BG, (1.1), Theorem 6] therefore applies with
epsilon=1/4:

\[
B_\Delta(X)\gg
 \frac{L(1,\chi)}{\tau(d)}
 \frac{X}{\sqrt{\ell\log X}}.
\]

For a fundamental discriminant, tau(d)/g is 2, 3, or 4, according to the
2-adic valuation of d. Also 1<=P_Delta<=zeta(2). After substitution, the ratio
in (10) is bounded below by a positive absolute multiple of E_Delta.
Equation (5) makes it tend to infinity.

**Intermediate discriminants:
(log X)^(1/8) < d <= (log X)^3.**
Let alpha=log d/loglog X, so 1/8<alpha<=3.
In [BG, Theorem 5], kappa is instead defined by
h/g=(log X)^(kappa*log2), and

\[
\kappa\le \frac{\alpha}{2\log2}+o(1)
\]

uniformly, from h<=C*sqrt(d)*log d.
For beta=0 their exponent is the continuous nonincreasing function

\[
\mathcal E(t)=
\begin{cases}
-1/2,&0\le t\le1/2,\\
-1+t(1-\log(2t)),&1/2<t<1,\\
-t\log2,&t\ge1.
\end{cases}
\]

Theorem 5 with a fixed L=3 applies, including its auxiliary lower bound on
the exponent, and gives B_Delta(X)=X*(log X)^(E(kappa)+o(1)).
The normalized exponent in (10) is at least

\[
\frac{\alpha}{2}+\frac12+
 \mathcal E\!\left(\frac{\alpha}{2\log2}\right)+o(1).
\]

Writing t=alpha/(2log2), the main part is t*log2 for t<=1/2,
-1/2+t*(1-log t) for 1/2<=t<=1, and 1/2 for t>=1.
It is at least 1/16 throughout 1/8<=alpha<=3.
Hence the ratio in (10) is at least (log X)^(1/32) once X is sufficiently large.
The threshold may be ineffective; the limit statement does not require an effective
threshold.

**Large discriminants: d>(log X)^3 and d=o(X).**
For the principal form a=u=1. [BG, Theorem 2] gives

\[
B_\Delta(X)=\frac{\pi X}{2\sqrt d}
+O\!\left(\sqrt X+\tau(d)
 \left(\frac{X\log X}{d}+\frac X{d^{3/4}}\right)\right).
\]

The relative error tends to zero in this range, using tau(d)=d^(o(1)).
The ratio in (10) is asymptotic to (pi/2)*sqrt(log X).

These ranges establish (10), provided the stated uniform versions of the BG
inputs are read as in their theorem statements and notation paragraph.
No estimate for a nonprincipal form is silently substituted for the principal one.

### 6.2 Returning to actual disk distances

For the principal lattice, a centered fundamental parallelogram can be chosen
with rho=O(sqrt(d)) uniformly in d.

If d=o(R^2), equations (7)--(8) are uniform:
n_R~2*pi*R^2/sqrt(d), and the lower radius in (8) has square asymptotic to4R^2.
Apply (10) at that lower radius. The logarithms of n_R and R^2 are comparable
(their ratio is between1/2+o(1) and1+o(1)), so

\[
\frac{\operatorname{Dist}(S_R)}
 {n_R/\sqrt{\log n_R}}\longrightarrow\infty
\quad(d\to\infty,\ n_R\to\infty).
\tag{11}
\]

If instead d>=epsilon*R^2 along a subsequence, the disk meets only O_epsilon(1)
horizontal lattice rows, because the row spacing is sqrt(d)/2.
Any circle centered at any point intersects each row in at most two points.
A single pin in S_R then sees at least (n_R-1)/(2J) distinct positive distances,
where J is the bounded row count. This again makes the normalized ratio diverge.

A subsequence argument combines the two cases. Thus growing fundamental
discriminants cannot rescue this full-disk self-distance family by staying before
the fixed-field Bernays regime.


### 6.3 An exactly balanced disjoint disk partition

There is a direct bipartite version which does not require a theorem about arguments
of algebraic integers. Write

\[
\Lambda=\{m+k(\beta+is):m,k\in\mathbb Z\},
\qquad
\beta\in\{0,1/2\},\quad s=\sqrt d/2,
\]

and define

\[
A_R=\{z\in\Lambda:|z|\le R,\ \Im z>0\},
\qquad B_R=-A_R.
\]

These sets are disjoint and have exactly the same cardinality n_R.
Their union omits just the real-axis row of the full disk.

Take a lattice vector v on row k>=2. Choose the row of a to be ceil(k/2), and choose
its real coordinate from the lattice on that row within1/2 of Re(v)/2. Then b=a-v
lies on row -floor(k/2), so a is in the positive half-plane and b is in the negative
half-plane. Both a-v/2 and b+v/2 have magnitude at most

\[
\rho_*=\frac12\sqrt{1+s^2}.
\]

Therefore every such v with |v|<=2(R-rho_*) is an actual cross difference.
Vectors on negative rows may be negated without changing their norm.
Only rows k=0,+1,-1 are untreated. Each contains at most4R+1 lattice vectors of
length at most2R, so they account for at most12R+3 distinct norm values.

If Cross(A_R,B_R) denotes the number of distinct cross distances, this proves

\[
B_\Delta(4(R-\rho_*)^2)-(12R+3)
 \le \operatorname{Cross}(A_R,B_R)
 \le B_\Delta(4R^2).
\tag{12}
\]

For fixed Delta the subtracted term is negligible, while

\[
n_R\sim\frac{\pi R^2}{2v_\Delta}.
\]

Thus the exact leading coefficient for this balanced disjoint family is

\[
\operatorname{Cross}(A_R,B_R)
 \sim\frac{8E_\Delta}{\pi}
       \frac{n_R}{\sqrt{\log n_R}}.
\tag{13}
\]

Its minimum is approximately1.40899686711510, at the hexagonal lattice.

The moving-discriminant error comparison is separate from the fixed-field limit.
Assume d=o(R^2) and set X_-=4(R-rho_*)^2. Then X_-~4R^2 and d=o(X_-).
The O(R) loss in (12) is negligible for the following explicit reasons:

* If d<=(log X_-)^3, (10) eventually gives
  B_Delta(X_-) >= X_-/(sqrt(d)*sqrt(log X_-)).
  Hence B_Delta(X_-)/sqrt(X_-) >= sqrt(X_-)/(log X_-)^2 -> infinity.
* If d>(log X_-)^3, Theorem2 gives
  B_Delta(X_-)/sqrt(X_-) ~ (pi/2)*sqrt(X_-/d) -> infinity.

Thus 12R+3=o(B_Delta(X_-)) in both ranges. Also the discarded real-axis row
has at most2R+1 points, whereas the full disk has asymptotically
2*pi*R^2/sqrt(d) points. Its relative contribution is O(sqrt(d)/R)=o(1), giving
n_R~pi*R^2/sqrt(d). Together with (10) and the comparable logarithms this proves
divergence of the normalized cross count when d->infinity.

If d>=epsilon R^2, B_R meets only a bounded number J of horizontal rows;
any pin in A_R sees at least n_R/(2J) distances to B_R. This handles the remaining
subsequences whenever n_R tends to infinity. No equalizing trims are introduced:
the two cardinalities are equal from the outset by B_R=-A_R.

This is a genuine balanced disjoint construction family. Its failure to improve the
target order is established by actual cross differences. The row construction and its
fixed-discriminant coefficient were independently reviewed by two other agents;
neither found a sign, staggering, or cardinality issue.

## 7. Limits for the actual Erdos661 search

The conclusions cover full disk self-distance palettes and the exact positive/negative
half-disk partition of Section6.3. They do not give a lower bound for arbitrary disjoint
A,B with equal cardinalities.

For two separated disk centers, the difference window is a displaced disk.
It is not legitimate to replace its actual norm image by every represented integer
in its radial envelope without a directional representation argument.
For different lattice cosets, the relevant arithmetic count also has residue or ray
conditions. Sparse or selectively colored disks require yet another realization
argument.

Consequently this note rejects the proposed mechanism “make the principal Bernays
constant small by varying the imaginary quadratic discriminant” for full disks and
for the balanced disjoint half-disk family.
It does not claim a solution or disproof of Erdos661, nor a theorem covering all
varying fields, all ideals, all orders, or all bipartite masks.

## Primary references inspected

[BMO] D. Brink, P. Moree, R. Osburn, *Principal forms X^2+nY^2 representing many
integers*, Section2, formula(4), and the principal-form/genus discussion.
https://arxiv.org/pdf/1003.1094
Published version repository:
https://researchrepository.ucd.ie/server/api/core/bitstreams/154aa230-645b-4a76-b2eb-65d9ffc58ace/content

[MO] P. Moree, R. Osburn, *Two-dimensional lattices with few distances*,
Theorem1, Sections2 and5.
https://webdoc.sub.gwdg.de/ebook/serien/e/mpi_mathematik/2006/46.pdf

[BG] V. Blomer, A. Granville, *Estimates for representation numbers of quadratic
forms*, Duke Math. J.135(2006), no.2. Introduction, Theorems2,5,6, and the notation
paragraph specifying uniformity and ineffective constants.
https://dms.umontreal.ca/~andrew/PDF/quadraticforms.pdf

No novelty is asserted. No remote refs were changed in preparing this note.
