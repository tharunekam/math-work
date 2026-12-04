# A discrete obstruction for short unit-orbit shell constructions

Author/reviewer: w32 / pr_audit.
Date: 2026-12-04.
Status: ordinary mathematical proof, independently checked in outline by root. No Lean checker receipt, novelty claim, or solution of Erdos661.erdos_661 is asserted.

## 1. Exact theorem

Let epsilon be a complex number of absolute value one. Suppose
  tau = epsilon + epsilon^(-1)
is algebraic over Q of degree D. Let L>=1 be an integer with 2L<=D, and let C be a nonempty finite set of positive rational numbers, of cardinality r.

Define
  A = {c epsilon^i : c in C, 0<=i<L},
  B = {c epsilon^j : c in C, L<=j<2L}.

Then A and B are disjoint, each has n=rL points, and their ordinary Euclidean cross-distance set has at least
  (2L-1) r(r+1)/2
values. In particular it has at least n values.

This covers arbitrary numbers of rational radial shells. It applies to norm-one algebraic units in non-CM fields whenever their trace has the stated degree, but requires no unit or integrality hypothesis. It also applies to roots of unity satisfying the degree condition.

## 2. Trace polynomials and rational independence

Define polynomials over Z by
  P_0(X)=2, P_1(X)=X,
  P_(t+1)(X)=X P_t(X)-P_(t-1)(X).

Direct multiplication shows
  P_t(tau)=epsilon^t+epsilon^(-t)=:tau_t.
For every t>=1, P_t is monic of degree t. This follows immediately by induction: the leading term from X P_t cannot cancel against P_(t-1).

Consequently:

1. If 1<=t<D, tau_t is irrational. Otherwise P_t(X)-tau_t would be a nonzero rational polynomial of degree t<D vanishing at tau.
2. If 1<=s<t<D, the three numbers 1,tau_s,tau_t are linearly independent over Q. Any nontrivial relation gives a rational polynomial of degree at most t<D. Its coefficient at degree t first forces the tau_t coefficient to vanish, then the degree-s coefficient and the constant term vanish.
3. epsilon^m!=1 for 1<=m<D. Otherwise P_m(tau)=2 gives the same forbidden polynomial relation.

These statements require only the degree bound. They do not assume that epsilon has infinite multiplicative order.

## 3. Distances recover the exponent difference and unordered radii

For positive rational c,d and t>=1,
  |c-d epsilon^t|^2 = c^2+d^2-cd tau_t.                (1)

Suppose two expressions with 1<=s,t<D agree:
  c^2+d^2-cd tau_t = c'^2+d'^2-c'd' tau_s.            (2)

If s!=t, the rational independence in section 2 contradicts (2), since both cd and c'd' are nonzero. Therefore s=t.

Now irrationality of tau_t makes the rational constant and its rational coefficient agree separately:
  cd=c'd',
  c^2+d^2=c'^2+d'^2.
Positivity gives c+d=c'+d', because their squared sums are equal. Thus c,d and c',d' are the two roots, with multiplicity, of the same quadratic
  X^2-(c+d)X+cd.
The unordered pairs {c,d} and {c',d'} are equal.

Conversely, the same t and the same unordered radii give the same expression. Therefore, among all positive differences t<D, the squared distance determines exactly t and the unordered radial pair.

## 4. Point counts, disjointness, and all attained differences

If c epsilon^i=d epsilon^j, absolute values give c=d. Then epsilon^(i-j)=1. For exponents between 0 and 2L-1, any nonzero difference has absolute value below D, which section 2 excludes.

Hence every displayed representation of an A or B point is unique, the two exponent blocks do not meet, and
  |A|=|B|=rL.

Every integer t in 1,...,2L-1 occurs as j-i with i in 0,...,L-1 and j in L,...,2L-1:

- for 1<=t<=L, use i=L-t and j=L;
- for L<=t<=2L-1, use i=0 and j=t.

For each t, every unordered pair of radii from C, including repeated radii, is available because the same C is used in both colors. There are r(r+1)/2 such pairs. Section 3 proves that all values indexed by different t or different unordered pairs are distinct.

Squaring is injective on nonnegative real distances, so the same count holds for ordinary distances. Finally,
  (2L-1)r(r+1)/2 >= rL
because r>=1 and L>=1.

## 5. A more general interface

The collision argument applies to any finite positive rational radius sets C and E and any finite exponent sets I,J whose nonzero absolute cross differences are below D.

For every attained nonzero absolute difference t, the distance values recover t and the unordered pair drawn from C times E. The number of such unordered pairs is at least |C||E|/2. Thus
  |Delta(A,B)| >= |T| |C||E|/2,
where T={|i-j|:i in I,j in J,i!=j}, provided all elements of T are below D.

The same proof works over a fixed real coefficient field F_0 in place of Q: take positive radii in F_0 and require tau to have relative degree D over F_0. One must not enlarge the coefficient field to one already containing tau and retain the old degree.

## 6. What this rules out and what remains

This is an actual discrete distance bound, rather than a bound on an arithmetic or continuous envelope. Growing the trace degree while keeping the exponent blocks shorter than half that degree forces many distances even when the number of radial shells grows. Thus the simple high-degree construction using consecutive norm-one unit powers on arbitrary positive rational shells cannot achieve o(n/sqrt(log n)) in this range.

The proof does not cover long exponent blocks with differences at least D. After reducing P_t modulo the minimal polynomial of tau, rational-affine relations among 1,tau_s,tau_t can occur; degree two already makes every triple dependent. It also does not cover arbitrary algebraic radii whose coefficient field contains tau, arbitrary translations of just one color, or arbitrary subsets of a higher-degree number field.

Those are substantive remaining avenues. In particular, deciding when long-orbit traces have a rational-affine relation is the next precise obstruction problem; no blanket exclusion of long non-CM unit orbits is asserted here.
