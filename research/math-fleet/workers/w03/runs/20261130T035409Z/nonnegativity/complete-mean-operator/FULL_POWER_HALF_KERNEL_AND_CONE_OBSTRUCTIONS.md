# The complete mean as a half-power kernel, and two operator obstructions

## Result and precise scope

This note investigates a probabilistic and symmetric-function route after
all relevant prime powers have been grouped. It supplies:

1. A consistent positive semidefinite kernel whose anti-diagonal sum is
   exactly the full degree-complete coefficient \(e_n\), with every even
   logarithmic order and every contributing prime power included.
2. A positive explicit diagonal component at every even target degree,
   and precise remaining entrywise or signed-budget conditions.
3. An actual degree-four example in which prime-power completion takes a
   Schur-positive squarefree characteristic outside the Schur-positive cone.
4. A completed odd-prime example showing that no positive constant can
   make index doubling dominate the original kernel in matrix order.

The positive semidefinite property alone does not prove a coefficient
sign. That limitation was already established for squared logarithms
in the prior reports. The half-power regrouping below sums all orders
and powers, and the two cone obstructions concern that completed model.
The algebraic square identity is used as a change of grouping, not
presented as a novelty claim.

One predetermined stress entry, \((4,102)\) at total degree 106,
is evaluated exactly. It is positive even though its power correction
is negative. No further entries or coefficient range were searched.
The sufficient kernel inequalities are not proved in general.
There is no full nonnegativity or Lean claim.

## 1. Normalization and a globally consistent finite kernel

Retain the reviewed definitions
\[
\Pi_N=\prod_{p\le N}p,\qquad
D_N=\prod_{p\le N}(1+1/p),\qquad
C_d(x)=\prod_{e\mid d}(1-x^e)^{\mu(d/e)},\quad C_1=1-x.
\]
For squarefree \(d\), set
\[
R_d=C_d^{\mu(d)},\qquad
G_d=R_d^{1/2}-R_d^{-1/2}.
\tag{1}
\]
The powers are the unique constant-one formal binomial powers in
\(\mathbb Q[[x]]\). Thus \(G_d(0)=0\), and
\[
G_d^2=R_d+R_d^{-1}-2=2H_d.
\tag{2}
\]
The orientation \(R_d=C_d^{\mu(d)}\) only changes the sign of
\(C_d^{1/2}-C_d^{-1/2}\); a product of two coefficients is unchanged.

Choose a random squarefree divisor \(D\mid\Pi_N\) by independent prime
inclusion with probability \(1/(p+1)\). Its probability is
\(1/(dD_N)\) at \(d\). Write \(g_j(d)=[x^j]G_d\).
For positive integers i,j, choose \(N\ge\max(i,j)\), and define
\[
\boxed{\Gamma_{ij}=
\sum_{a\mid\gcd(i,j)}\frac1a
\mathbb E_N\!\left[
 {\bf1}_{\operatorname{rad}(a)\mid D}\,
 g_{i/a}(D)g_{j/a}(D)\right].}
\tag{3}
\]

This does not depend on the chosen cutoff N. If \(p>N\), the identity
\[
R_{dp}(x)=R_d(x)/R_d(x^p)
\]
shows that adjoining p does not change any needed coefficient through
degree \(\max(i,j)\). Also \(p\nmid a\) for each divisor in (3).
Averaging that new prime therefore multiplies every summand by one.
All assertions are finite formal-series identities; an infinite
random integer or an analytic interchange is unnecessary.

The higher-power restrictions in (3) are essential. They retain the
probabilities of forced primes, including a forced prime greater than
the lower coefficient degree. Dropping such a probability would change
the full catalogue normalization.

### Positive semidefiniteness

For a finite set of indices at most N, define the finite feature vector
\[
v_i(D,a)=
\frac{{\bf1}_{a\mid i}{\bf1}_{\operatorname{rad}(a)\mid D}}
{\sqrt a}\,g_{i/a}(D),
\qquad 1\le a\le N.
\]
Then
\[
\Gamma_{ij}=\mathbb E_N\sum_{a=1}^N v_i(D,a)v_j(D,a).
\tag{4}
\]
Consequently every finite matrix \((\Gamma_{ij})\) is positive
semidefinite. Its entries, rather than just its diagonal, still require
sign control.

## 2. Exact connection to the actual growing-cutoff target

For \(n\ge2\), the full normalized coefficient is
\[
e_n=\frac1{D_n}\sum_{m\mid n\Pi_n}\frac{[x^n]H_m}{m}.
\]
Write \(m=a d\), where \(d=\operatorname{rad}(m)\).
The reviewed power identity gives \(C_m(x)=C_d(x^a)\).
A nonzero coefficient requires \(a\mid n\), and precisely the pairs
\[
a\mid n,\quad d\mid\Pi_n,\quad \operatorname{rad}(a)\mid d
\]
occur. Using (2) and then multiplying the two zero-constant series,
\[
\boxed{e_n=\frac12\sum_{i=1}^{n-1}\Gamma_{i,n-i}.}
\tag{5}
\]

For each term of this anti-diagonal, \(a\mid i,n-i\) implies
\(a\mid n\). Therefore its required exponents are present in the
actual modulus \(n\Pi_n\): no enlarged fixed modulus has replaced
the prescribed one. Conversely, noncontributing higher powers vanish.
This is where the consistent kernel and the degree-dependent target meet.

The established coefficient bridge gives
\[
b(n,q)=n\prod_{p\le n}(p+1)\,e_n
\]
for every prime \(q>n\). The multiplier is positive. Formula (5)
therefore describes exactly the nonnegativity conjunct under review,
with the already reviewed first-cyclotomic normalization.

### An explicit positive diagonal component

Let
\[
c_m=\binom{2m-2}{m-1}/4^{m-1}.
\]
On the event that no prime at most m is selected,
\[
G_1(x)=-x(1-x)^{-1/2},\qquad g_m(1)=-c_m.
\]
That event has probability \(1/D_m\). The a=1 term of (3)
is a square. For \(m\ge2\), the separate term a=m contributes
\(1/[m\prod_{p\mid m}(p+1)]\), since \(g_1(d)=-1\)
for every squarefree d. All remaining diagonal terms are nonnegative.
Thus
\[
\boxed{\Gamma_{mm}\ge
\frac{c_m^2}{D_m}+
\frac1{m\prod_{p\mid m}(p+1)}>0\quad(m\ge2),}
\tag{6}
\]
and \(\Gamma_{11}=1\). These are two different terms of (3);
they must not be counted twice when m=1.

For an even index \(2m\), the exact residual budget is
\[
e_{2m}=\frac12\Gamma_{mm}
       +\sum_{i=1}^{m-1}\Gamma_{i,2m-i}.
\]
In particular,
\[
e_{2m}\ge\frac12\left\{\frac{c_m^2}{D_m}
+\frac1{m\prod_{p\mid m}(p+1)}\right\}
-\sum_{i=1}^{m-1}\max(0,-\Gamma_{i,2m-i})
\tag{7}
\]
for m>=2. The positive diagonal is a component in this regrouped
identity; it is not an unconditional lower bound for \(e_{2m}\).
No disjointness from previously used partition reservoirs is asserted.
At an odd degree there is no diagonal term:
\(e_{2m+1}=\sum_{i=1}^m\Gamma_{i,2m+1-i}\).

Entrywise nonnegativity of the completed kernel would suffice for every
index. It is stronger than (5), and neither positive semidefiniteness nor
the single stress value below proves it.

## 3. A precise odd-prime criterion and its matrix-order obstruction

Define \(A_{ij}\) by (3) using only odd primes, with the odd-prime
normalizer and hence only odd a. The finite-cutoff and positive
semidefinite arguments remain valid.

For odd d, \(C_{2d}(x)=C_d(-x)\), so
\[
R_{2d}(x)=R_d(-x)^{-1},\qquad G_{2d}(x)=-G_d(-x).
\]
Sorting the a terms in (3) by their exact power of two proves
\[
\boxed{\Gamma_{ij}=
\frac{2+(-1)^{i+j}}3 A_{ij}
+\sum_{v=1}^{v_2(\gcd(i,j))}
\frac{(-1)^{(i+j)/2^v}}{3\cdot2^v}
A_{i/2^v,j/2^v}.}
\tag{8}
\]
The signs in the last term are retained. This is a matrix-indexed
version of the previously established two-adic transfer; it is not
an assumption that power corrections are positive.

In particular,
\[
\Gamma_{2i,2j}-\tfrac12\Gamma_{ij}
=A_{2i,2j}-\tfrac13 A_{ij}.
\tag{9}
\]
Putting \(B_{ij}=\Gamma_{ij}-A_{ij}/3\) gives
\[
B_{2i,2j}=\tfrac12B_{ij}
+\tfrac23(A_{2i,2j}-A_{ij}/4).
\]
Thus a precise sufficient condition is
\[
A_{ij}\ge0,\qquad A_{2i,2j}\ge A_{ij}/4
\quad\hbox{for all positive i,j}.
\tag{10}
\]
To prove sufficiency, divide i,j by their common power of two.
At the base, (8) gives \(B=0\) for mixed parity and
\(B=2A/3\) when both indices are odd. The recurrence then
preserves \(B\ge0\), hence \(\Gamma\ge0\) entrywise.
The scalar quarter argument is reused here. Condition (10)
remains a sufficient entrywise condition, not a theorem of this note.

### No positive Loewner lower bound exists

One cannot obtain (10) by a stronger matrix-order domination
\((A_{2i,2j})\succeq c(A_{ij})\), for any c>0.
For the completed odd-prime model, through degree four,
\[
g_1(d)=-1,\qquad g_2(d)=-1/2,\qquad g_4(d)=-5/16
\tag{11}
\]
for every squarefree odd d.
Indeed, the only possibly active odd prime is 3, and
\[
R_d(x)\equiv(1-x)(1-x^3)^{-\epsilon_3}\pmod{x^5}.
\]
Its change to G through degree four is
\(\epsilon_3 x^3\{(1-x)^{1/2}+(1-x)^{-1/2}\}/2\).
The brace has zero linear coefficient, so g4 is unchanged.
Indices 1,2,4 have no nontrivial odd dilation in their pairwise gcds.
Consequently
\[
A_{11}=1,\ A_{12}=1/2,\ A_{22}=1/4,\quad
A_{24}=5/32,\ A_{44}=25/256.
\]

For the test vector \(z=(5,-8)\),
\[
\sum_{i,j=1}^2z_i z_j A_{ij}=1,\qquad
\sum_{i,j=1}^2z_i z_j A_{2i,2j}=0.
\tag{12}
\]
The second sum is the square of
\(5(-1/2)-8(-5/16)=0\); the first is the square of -1.
Therefore no c>0 has the stated matrix-order property.
At the candidate constant 1/4, the difference matrix is
\[
\begin{pmatrix}0&1/32\\1/32&9/256\end{pmatrix},
\]
whose determinant is \(-1/1024\).
This is a completed-cutoff obstruction to a natural Hilbert-space
lower bound, not a fixed-modulus tail example. It does not disprove
the weaker entrywise condition (10).

## 4. Actual prime-power completion destroys Schur positivity

For a partition \(\lambda\vdash n\), let \(\mathcal M_n(\lambda)\)
be the reviewed normalized Ramanujan moment in the actual modulus
\(n\Pi_n\), and let \(z_\lambda=\prod k^{m_k}m_k!\).
Introduce independent symmetric-function power sums \(p_k\), and set
\[
\mathfrak F_n=\sum_{\substack{\lambda\vdash n\\\ell(\lambda)\ {\rm even}}}
\mathcal M_n(\lambda)\frac{p_\lambda}{z_\lambda}.
\tag{13}
\]
This is the Frobenius characteristic of the central class function
equal to the moment on even-length cycle types and zero otherwise.
Its trivial-character coefficient is \(e_n\).
A Schur-positive characteristic would therefore suffice, but
prime-power completion does not preserve that cone.

At n=4, the only included types are \(1^4,(2,2),(3,1)\).
Their squarefree moments are \(1,1,1/4\). The full moments are
\(1,5/3,1/4\). To see the sole change, at prime two the
(2,2) factors of exponents zero, one, and two contribute
\[
1+\tfrac12+\tfrac{(-2)^2}{4}=\tfrac52;
\]
division by \(1+1/2\) gives \(5/3\). Higher powers vanish.
The squarefree factor is one. For (3,1), prime three contributes
\((1-2/3)/(1+1/3)=1/4\), and all other factors are one.
The identity cycle type has moment one in either model.
Thus
\[
\mathfrak F_4^{\rm sf}=\frac{p_1^4}{24}
+\frac{p_2^2}{8}+\frac{p_3p_1}{12},\qquad
\mathfrak F_4=\mathfrak F_4^{\rm sf}+\frac{p_2^2}{12}.
\tag{14}
\]

For completeness, the characters on the three used classes are:

| Irreducible type | \(1^4\) | \((2,2)\) | \((3,1)\) |
| --- | ---: | ---: | ---: |
| (4) | 1 | 1 | 1 |
| (3,1) | 3 | -1 | 0 |
| (2,2) | 2 | 2 | -1 |
| (2,1,1) | 3 | -1 | 0 |
| (1,1,1,1) | 1 | 1 | 1 |

The three-dimensional standard representation has trace equal to
the number of fixed letters minus one. Its sign twist agrees on
these even permutations. The two-dimensional representation is the
permutation action on the three pairings, with its constant line
removed. These descriptions directly give the displayed entries.
The two one-dimensional rows are immediate.

Taking the character inner products in (14) gives
\[
\boxed{\mathfrak F_4^{\rm sf}
=\tfrac14(s_4+s_{22}+s_{1111}),}
\]
but
\[
\boxed{\mathfrak F_4
=\tfrac13s_4-\tfrac1{12}s_{31}
+\tfrac5{12}s_{22}-\tfrac1{12}s_{211}
+\tfrac13s_{1111}.}
\tag{15}
\]
The squarefree input is Schur-positive, whereas actual completion
introduces two negative irreducible coefficients. This is the
prescribed degree-four modulus \(4\Pi_4=24\), not an auxiliary
modulus. It rules out this positivity-preserving completion route;
the trivial coefficient is nevertheless \(e_4=1/3>0\).
Equivalently, the full central function is not positive definite:
its value \(5/3\) at a double transposition exceeds its identity
value one.

## 5. One prescribed all-order stress entry

The earlier squared-log cross moment at (4,6) was negative, and the
complete fourth-order coefficient at degree 106 was negative.
Neither fact determines the sign of the half-power kernel, which
sums all even logarithmic orders with a different allocation.
To test this distinction without a range scan, the single entry
\((4,102)\) was fixed before computation.

The exact completed value is
\[
\Gamma_{4,102}=
\frac{34628205533335986130676033003834764929395840600759912914592095124579533}
{70178264062225050822585117093939788529272432991795964050303586266827980800}
>0.
\tag{16}
\]
Only a=1,2 occur in (3). The squarefree term is positive; the
a=2 term is
\[
-\frac{4308942631166903222097005785039217}
{5633264965456720078708643248000204800}<0.
\]
Thus this entry includes an actual compensation after power grouping.
It is one exact arithmetic point, not evidence sufficient for (10)
or for a general sign.

The checker retains all 27 primes through 106. It conditions on
the 16 cores from {2,3,5,7}. Products of two remaining primes exceed
106, so the established square-root-core identity applies to the
half powers as well:
\[
\mathbb E(R_D^{\pm1/2}\mid b)\equiv
R_b^{\pm1/2}\prod_{p>7,\ p\le106}
\frac{p+R_b(x^p)^{\mp1/2}}{p+1}
\pmod{x^{107}}.
\]
Both short indices, 4 and 2, are smaller than every remaining prime,
so their G coefficients are fixed under that conditional average.
The forced-2 indicator in the a=2 term restricts small cores but
does not renormalize their probabilities. Prime 103 is explicitly
retained and inert for the needed degrees.

The program computes integer coefficients after substituting 4x,
using the exact exponential recurrence for the two half powers.
It imports no author engine and computes no complete e106.
The full result and source bindings are recorded separately.

## 6. Relation to existing work and remaining obligation

LOG_MOMENT_REDUCTION, especially its local moment formula and
Section 7.3, already supplies the negative mixed-moment and squared-log
cross-moment barriers. The w07 repeated-ones/correlation report already
explains why a Gram matrix need not have nonnegative entries or
anti-diagonal sums. This note does not count those generic facts
as new results.

The degree-complete U/V report supplies the Bernoulli model, exact
conditional prime probabilities, and simultaneous prime-power formula.
The w10 prime-power reduction supplies exponent stabilization and
the coefficient bridge. The new scope here is the all-order,
all-power kernel normalization, the concrete destruction of a
Schur-positive input by actual completion, and the failure of every
positive Loewner dilation constant in the completed odd model.

What remains is entrywise or aggregate control stronger than positive
semidefiniteness but weaker than the disproved cone assumptions.
Equations (5), (7), and (10) state exact possible bounds; none is
supplied by the Gram property. The positive stress entry does not
resolve them, and no additional scan is proposed.

### Same-project source pins

- LOG_MOMENT_REDUCTION.md: SHA256
  6fbc2791fe7355a791dbd7a049ad5f3facd587e774e6f16c4ae7950a03b0e17f.
- DEGREE_COMPLETE_UV_BALANCE.md: SHA256
  f52e2a987780a6591b6759ce200ff6ea6fe5f94e779b1391c855f6296f1da727.
- W10_PRIME_POWER_REDUCTION.md: SHA256
  5b6a775bf6066e4ea630b6dcd37e090e8aaca1b8346f61fd6b69158b0f701c50;
  same-repository source commit 96c1569854090874e2fe296785bb217dbc508f45,
  Git blob a8488c1f7368f445ae8786fca6dc0e11b81f21ef.
- W07_REPEATED_ONES_AND_CORRELATION_BARRIERS.md: SHA256
  8058c017f1176f1ac63f5509ea60d4a6be57ac9d1e2ef65ca0b47d96452f5e53;
  same-repository source commit 75fe60b44c9b73913f62e6a7142aade8dd1f9cc0,
  Git blob 8f59cecca33508c9165bd4ac20875608c3406482.

The manifest binds the exact local copies and the new proof, checker,
and result. No frozen predecessor was edited, no remote write occurred,
and no claim is made about unreviewed literature status.
