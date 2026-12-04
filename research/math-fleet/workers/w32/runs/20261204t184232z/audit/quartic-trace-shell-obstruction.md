# Algebraic trace-radius shells in Q(zeta_8) and Q(zeta_12)

Worker w32; 2026-12-04. Ordinary proof plus an exact finite classification.
No Lean compilation or novelty is claimed. This is a construction obstruction,
not a solution of Erdos661.

## Statement

Let K=Q(sqrt(d),i), where d is2 or3. Let epsilon be an element of K with
epsilon*conj(epsilon)=1 and infinite multiplicative order. Put
tau=epsilon+epsilon^(-1), and tau_j=epsilon^j+epsilon^(-j).

Choose any finite set J of distinct positive integers for which tau_j>0.
Write r=|J|, let L>=1, and form the complete adjacent angle blocks

\[
 A=\{\tau_j\epsilon^a:j\in J,\ 0\le a<L\},\qquad
 B=\{\tau_j\epsilon^b:j\in J,\ L\le b<2L\}.
\]

Then A and B are disjoint, each has exactly n=rL points, and their COMPLETE
cross-distance palette satisfies

\[
|\Delta(A,B)|\ge n/132.
\tag{1}
\]

The radii lie in the real quadratic field and need not be rational. If the
radius1 is additionally included in both blocks, the same argument gives n/264
for the new common size n. Empty radial families are harmless; for the singleton
radius1 family the palette is already linear.

The constant is deliberately conservative. The proof excludes this structured
trace-radius family uniformly in epsilon, J, and L, but does not exclude
arbitrary algebraic radii or arbitrary unions of relative-norm shells.

## 1. Basic cardinalities and the full palette

Let P_0(T)=2, P_1(T)=T, and P_(j+1)(T)=T*P_j(T)-P_(j-1)(T).
Then tau_j=P_j(tau). For positive j,k, equality tau_j=tau_k implies

\[
(\epsilon^j-\epsilon^k)(1-\epsilon^{-j-k})=0.
\]

Infinite order therefore implies j=k. The chosen positive radii are distinct,
and different integral powers of epsilon are distinct. This proves both point
counts and disjointness of the angle blocks.

Every t=1,...,2L-1 occurs as b-a between the two blocks. Thus every unordered
radial pair j,k and every such t contributes the squared distance

\[
Q_{j,k,t}(\tau)=
4+P_{2j}(\tau)+P_{2k}(\tau)
-P_{j+k+t}(\tau)-P_{|j+k-t|}(\tau)
-P_{|j-k+t|}(\tau)-P_{|-j+k+t|}(\tau).
\tag{2}
\]

Equation(2) is the exact expansion of
tau_j^2+tau_k^2-tau_j*tau_k*tau_t.
It tracks the full cross palette, not merely a collection of repeated unit
distances.

For any one radius, the 2L-1 values tau_j^2*(2-tau_t) are distinct. Consequently

\[
|\Delta(A,B)|\ge 2L-1\ge L.
\tag{3}
\]

For L=1, a fixed point of A has squared distances to the r radial points of B
given by a quadratic polynomial in the radius. Each value has at most two
preimages, so

\[
|\Delta(A,B)|\ge r/2.
\tag{4}
\]

## 2. Bounded coefficients and good labels

Assume j!=k. The largest negative frequency j+k+t in(2) occurs exactly once.
Among the other three positive frequencies, multiplicity three would force
j=k=t. Hence every nonconstant Chebyshev coefficient of Q belongs to[-2,1].
A zero frequency contributes P_0=2 to the constant; the literal constant is2
or4 after this simplification.

Call a label {j,k},t good when none of its four negative frequencies equals2j
or2k. Then the two positive coefficients identify precisely the frequencies2j
and2k. The largest negative frequency identifies j+k+t. Therefore distinct good
labels give distinct polynomials Q.

For fixed j,t, each equation saying that one of the negative frequencies equals2j
has at most two possible k, and there are four frequencies. Equations saying that
a negative frequency equals2k have the same bound. Thus at most16 values of k
are bad for fixed j,t. A conservative bound is16r bad unordered pairs per t.
For r>=66 the number of good pairs is at least

\[
\binom r2-16r\ge r^2/4.
\tag{5}
\]

Any difference of two such polynomials has all nonconstant Chebyshev coefficients
in[-3,3]. Since P_m is monic of degree m for m>0, the leading ordinary coefficient
of a nonconstant difference has absolute value at most3.

Let m_tau be the primitive irreducible integer polynomial of tau, with positive
leading coefficient A_tau. Gauss's lemma implies that if a nonzero integer
polynomial vanishes at tau, its leading coefficient is divisible by A_tau.
Consequently, if A_tau>=4, distinct good labels in(2) have distinct numerical
values. Equations(3) and(5) already give a uniform linear bound in this case:
use(3) when r<=65, and use at least L*r^2/4 values when r>=66.

This argument depends on the integer polynomial coefficient bound; it does not
assume that the radii are rational.

## 3. The small-leading-coefficient classification

Write F=Q(sqrt(d)). Since K=F(i), a norm-one element epsilon has

\[
\tau\in F,\qquad 4-\tau^2\text{ a square in }F.
\tag{6}
\]

Both real conjugates of tau lie in[-2,2]. Indeed every embedding of these
cyclotomic CM fields commutes with complex conjugation.

If tau is an algebraic integer, then epsilon is an algebraic integer and all
its conjugates have absolute value1. Its powers have monic integer polynomials
of bounded degree with uniformly bounded coefficients, so only finitely many
powers are possible. This forces epsilon to have finite order. Thus the
infinite-order case has A_tau>=2.

For nonrational tau, write its primitive polynomial as

\[
A T^2+B T+C,\quad A\in\{2,3\}.
\]

The conjugate bounds imply |B|<=4A, |C|<=4A. The field condition gives

\[
B^2-4AC=d t^2,\quad t\in\mathbb Z_{>0},
\]

and the exact root bound is

\[
d t^2\le(4A-|B|)^2.
\]

These conditions give the complete following list.

| d | Primitive polynomial possibilities | Obstruction to(6) |
|---|---|---|
|2|2T^2 +/-4T+1|Norm of4-tau^2 is17/4, not a rational square|
|2|2T^2-1|4-tau^2=7/2, neither it nor half of it is a rational square|
|3|2T^2 +/-2T-1|Norm of4-tau^2 is33/4, not a rational square|
|3|3T^2 +/-6T+2|Norm of4-tau^2 is52/9, not a rational square|
|3|3T^2-4|4-tau^2=8/3, neither it nor one third of it is a rational square|
|3|3T^2-1|4-tau^2=11/3, neither it nor one third of it is a rational square|

For a rational number a, being a square in Q(sqrt(d)) is equivalent to a or a/d
being a rational square. This follows by comparing the sqrt(d) coefficient in
(u+v*sqrt(d))^2.

The accompanying exact script enumerates all914 coefficient triples per field,
uses reduced BigInt rational arithmetic and integer square roots, and produces
exactly these3 and6 nonrational candidates. None passes(6).
It also checks the12 reduced rational fractions of denominator2 or3 in[-2,2]
for each field. The only admissible infinite-order traces in that rational list
are tau=+/-2/3 for d=2.

Therefore every infinite-order norm-one element in K12 has A_tau>=4.
The same holds in K8 except for the rational traces +/-2/3.

Concrete nonrational examples covered by the main case are

\[
\epsilon_8=\frac{-3-8\sqrt2+i(12-2\sqrt2)}{17},
\qquad m_{\tau_8}(T)=17T^2+12T-28,
\]

and

\[
\epsilon_{12}=\frac{-3-4\sqrt3+i(-2+6\sqrt3)}{13},
\qquad m_{\tau_{12}}(T)=13T^2+12T-12.
\]

Their real and imaginary parts have squares summing exactly to1.

## 4. The exceptional trace +/-2/3

Here

\[
\tau_2=\tau^2-2=-14/9.
\]

Choose the larger parity class J' of J, so r'=|J'|>=r/2.
Restrict t to the even values2,4,...,2L-2; there are L-1 when L>=2.

For j,k in the same parity class and even t, every frequency in(2) is even.
Using P_(2m)(tau)=P_m(tau_2), equation(2) becomes an integer polynomial in tau_2.
The same coefficient bound and good-label recovery apply after all frequencies
are halved. Since the primitive polynomial of tau_2 has leading coefficient9,
distinct good labels still have distinct numerical values.

If r>=132 and L>=2, equations(5) and the parity restriction yield at least

\[
(L-1)(r')^2/4\ge Lr^2/32\ge n
\]

cross values. If r<=131, use(3), and if L=1, use(4).
Together with the nonexceptional case this proves(1) with the uniform constant132.

Adding the optional radius1 increases the number of radii by at most a factor2
when r>=1, giving the stated constant264. It does not remove any old cross values.

## 5. Why repeated unit distances do not contradict the obstruction

The exact identity

\[
\tau_j\epsilon^j=1+\epsilon^{2j}
\]

gives |1-tau_j*epsilon^j|=1. Thus these shells can contain many points at unit
distance from one chosen pin. Nevertheless the complete balanced cross palette
of the adjacent-block construction satisfies(1), and the version with an extra
radius1 satisfies its n/264 bound.

The obstruction addresses precisely this gap between rich pinned incidence and
a small complete cross palette. It makes no claim that every sparse shell
construction is of this form.

## Exact artifact receipt

Code:
audit/check_quartic_small_traces.js
blob288811993067733be6ad05ac5b62a5bb7111e068

Complete output:
audit/quartic-small-traces.json
blobdbb5912c2d2e312c173f9e22c7d04bcaf269c289

Execution: JavaScript function runSmallTraceClassification in functions V8,
using the exact code artifact and no floating-point square or sign tests.
Status: exhaustive within the finite bounds proved in Section3.
Per field:914 coefficient triples and12 reduced rational fractions examined.
Nonrational passes:0 in each field.
Rational low-leading-coefficient passes: +/-2/3 for d=2; none for d=3.

The code is directly executable with Node and prints the same JSON.
No remote refs were changed.
