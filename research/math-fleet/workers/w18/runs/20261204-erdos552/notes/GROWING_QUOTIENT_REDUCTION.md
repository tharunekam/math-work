# Growing multiplicative quotients: quantitative barrier and universality

Date: 2026-12-04. Lane: w18. These are paper deductions from published
theorems, independently reviewed within the fleet. They have not been
formalized in Lean. They do not prove or disprove Erdős 552(ii).

The fixed-subgroup argument in `QUOTIENT_COVER_BARRIER.md` leaves open
subgroups whose size grows with the field. This note gives two precise
conclusions about that remaining regime. In fixed characteristic, a
cover with minimum degree within a constant of the square root of its
order requires a subgroup of at least a specified power of the field
order. With unrestricted subgroup size, however, the quotient recipe
represents every symmetric cyclic reflection array. Thus allowing a very
large ambient field does not remove the original array-existence problem.

## 1. Notation and the additive matching supplied by a cover

Let F have order Q=p^a, where p is prime, and let H≤F* contain −1. Write

\[
d=|H|,\qquad q=[F^*:H]=(Q-1)/d.
\]

For a set S⊆P¹(F) of size m≥1, use the quotient labels [u−v] between
finite points and the identity label at∞. Reflection matchings on S×F*/H
give a graph of order mq and degree m−1. Assume it is C4-free and that
H contains h≠−1.

The projective normalization proved in `QUOTIENT_COVER_BARRIER.md` sends
one point of S to∞ and produces A⊆F with |A|=m−1 such that

\[
a_1+h a_2-(1+h)a_3=0,\qquad a_1,a_2,a_3\in A,
\]

holds only when a_1=a_2=a_3. Therefore the triples
(a,ha,−(1+h)a), indexed by a∈A, are a tricolored sum-free set in the
additive group F≅(Z/pZ)^a. Both h and 1+h are nonzero, including when
the characteristic is two and h is any nonidentity element of H.

## 2. A power lower bound on the subgroup size

Define

\[
\theta_p=\min_{\rho>0}
 (1+\rho+\cdots+\rho^{p-1})\rho^{-(p-1)/3},
\qquad \eta_p=\log_p\theta_p<1.
\]

The tricolored sum-free bound of Blasiak, Church, Cohn, Grochow, Naslund,
Sawin and Umans, Theorem 4.14, gives

\[
m-1\le 3\theta_p^a=3Q^{\eta_p}. \tag{1}
\]

The displayed normalization of the constant is also stated in
Kleinberg–Speyer–Sawin, Theorem 1. The sources and theorem locations are
listed below. The strict inequality θ_p<p follows directly by evaluating
the defining expression at ρ=1 and observing that its derivative there
is p(p−1)/6>0, so a slightly smaller positive ρ lowers the value.

Suppose, more generally than m=q, that the cover has degree

\[
m-1\ge\sqrt{mq}-C \qquad (C\ge0).
\]

Then √(mq)≤m−1+C≤m+C. Squaring nonnegative sides and dividing by m gives

\[
q\le m+2C+\frac{C^2}{m}
 \le 3Q^{\eta_p}+(C+1)^2.
\]

Here the last step uses m≥1 and (1). Consequently every such cover obeys

\[
\boxed{\quad
d\ge\frac{Q-1}{3Q^{\eta_p}+(C+1)^2}.
\quad} \tag{2}
\]

For each fixed characteristic p and fixed C, this requires
d≥(1/3+o(1))Q^(1−η_p). In particular, d merely tending to infinity is
insufficient: any d=o(Q^(1−η_p)) is excluded for this construction.

In characteristic two, the minimum occurs at ρ=1/2, and

\[
\theta_2=\frac{3}{2^{2/3}},\qquad
\eta_2=\log_2 3-\frac23=0.918295834\ldots.
\]

Thus the required subgroup size is at least
(1/3+o(1))Q^0.081704165… for fixed C. The hypothesis h≠−1 is essential:
the characteristic-two subgroup H={1} is excluded and is exactly the
conference family that supplies covers at q=Q−1. The exponent in (2)
depends on p; no fixed positive exponent uniform in unbounded
characteristic is being asserted.

## 3. A field realizes every finite symmetric off-diagonal cyclic array

**Universality statement.** Fix integers q≥2 and m≥2. Given arbitrary
labels

\[
a_{ij}=a_{ji}\in\mathbb Z/q\mathbb Z\qquad(1\le i\ne j\le m),
\]

there are a finite field F of order Q, a multiplicative character χ of
order q with χ(−1)=1, and distinct u_1,…,u_m∈F such that

\[
\chi(u_i-u_j)=\zeta_q^{a_{ij}}
\qquad(i\ne j). \tag{3}
\]

Only off-diagonal entries are prescribed. A character value at a zero
difference cannot realize an arbitrary diagonal entry.

Choose an odd prime p coprime to 2q. Powers Q=p^e with e a multiple of
φ(2q) satisfy Q≡1 mod 2q and can be arbitrarily large. In particular,
choose one with

\[
Q>16m^2q^{2m}. \tag{4}
\]

The cyclic group F* has a character χ of order q. Since q divides
(Q−1)/2, χ(−1)=1. Its kernel H has index q and contains −1. This choice
uses powers of a fixed prime, so no assertion about small primes in
arithmetic progressions is needed.

The prescribed-coset estimate of Even-Zohar–Farber–Mead, Lemma 6.6,
states that for distinct v_1,…,v_r∈F and any prescribed H-cosets C_i,
the number of x such that x−v_i∈C_i for all i is at least

\[
\frac{Q}{q^r}-(r-1)\sqrt Q-\frac rq. \tag{5}
\]

Their Appendix/Section 7 proves this estimate from Weil's character-sum
bound. Each solution automatically avoids all v_i, because the cosets
contain only nonzero elements.

Start with any u_1. If u_1,…,u_r have been chosen, prescribe

\[
C_i=\chi^{-1}(\zeta_q^{a_{i,r+1}})
\qquad(1\le i\le r).
\]

For 1≤r≤m−1, (4) implies √Q>4m q^m and hence
Q/q^r>4m√Q. The two negative terms in (5) total at most
m√Q+m/2<2m√Q. Thus (5) is positive and supplies a new u_(r+1).
Its differences realize every newly prescribed label. The reverse
orientations agree because χ(−1)=1 and a_ij=a_ji. Induction proves (3).

The numerical field-size bound is deliberately generous. Its role is
only to make the existential construction explicit, not to suggest an
efficient parameter family for the Ramsey problem.

## 4. Exact consequence for the cyclic reflection subclass

For the off-diagonal array a, form the graph on {1,…,m}×Z/qZ with
matchings

\[
(i,x)\sim(j,a_{ij}-x),\qquad i\ne j.
\]

A simple four-cycle must visit four distinct fibers: an immediate return
to a fiber uses the inverse matching and returns to the same vertex.
For distinct i,j,k,l, following the four matchings returns to the
starting coordinate exactly when

\[
a_{ij}-a_{jk}+a_{kl}-a_{li}=0\pmod q. \tag{6}
\]

Consequently the graph is C4-free precisely when every alternating sum
in (6) is nonzero. Under the identification F*/H≅Z/qZ induced by χ,
(3) realizes exactly this graph by the quotient-field recipe. The graph
order and degree remain mq and m−1; enlarging F does not enlarge the
graph after quotienting.

In particular, for each q≥2 the following two existence assertions are
equivalent:

1. There is a symmetric q-by-q off-diagonal array over Z/qZ satisfying
   all the nonvanishing conditions (6).
2. Some finite field F, some subgroup H containing −1 of index q, and
   q distinct base points give a C4-free quotient reflection cover of K_q.

The forward implication is the universality construction. The reverse
implication is immediate because a finite-field multiplicative quotient
is cyclic, so its labels give such an array.

This equivalence concerns cyclic reflection matchings. It does not cover
general inverse-paired permutations. It also supplies no new q for which
the required array exists: the values a_ij already have to satisfy (6)
before the field representation is built. Thus an unbounded subgroup
size removes a representation restriction, while the global existence
condition needed for a bounded-gap family of cover parameters remains.

## 5. Primary references and review record

- J. Blasiak et al., *On Cap Sets and the Group-theoretic Approach to
  Matrix Multiplication*, Discrete Analysis 2017:3, Theorem 4.14.
  [Article PDF](https://arxiv.org/pdf/1605.06702),
  [DOI 10.19086/da.1245](https://doi.org/10.19086/da.1245).
- R. Kleinberg, D. E. Speyer and W. Sawin, *The growth rate of tri-colored
  sum-free sets*, Discrete Analysis 2018:12, Theorem 1.
  [Article PDF](https://arxiv.org/pdf/1607.00047),
  [DOI 10.19086/da.3734](https://doi.org/10.19086/da.3734).
- C. Even-Zohar, M. Farber and L. Mead, *Ample simplicial complexes*,
  European Journal of Mathematics 8 (2022), 1–32, Lemma 6.6 and
  Theorem A.1/Section 7.
  [Open article](https://link.springer.com/article/10.1007/s40879-021-00521-5).

The parent independently derived the universality argument and located
the exact prescribed-coset lemma. The Counting agent independently
checked (1)–(2), the off-diagonal qualification, the character-sum
realization argument, and the conservative field-size bound (4).
These are paper results; the verified Lean helper sources remain frozen
at the prior successful CI receipt, and the full Erdős target remains open.
