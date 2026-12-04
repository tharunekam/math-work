# Uniform norm-one multipliers: an exact denominator budget

Status: ordinary mathematical proof, independently reviewed by the parent.
This note does not prove Erdős 661 and does not claim a lower bound for the
actual distance palette of arbitrary finite sets. It rules out a specific
proposed certificate: obtain a uniformly large norm-preserving orbit for
every cross difference by using one common family of bounded-denominator
multipliers, while ignoring the lattice index needed to make all those
multipliers integral on all differences.

## 1. Setting and the integral representation bound

Let K/F be a CM quadratic extension, let d = [F:Q], and write a bar for
complex conjugation. Let O_K and O_F be the integer rings. Put
w_K = |mu(K)|, the number of roots of unity in K.

For a nonzero integral ideal J of O_K, write N_{K/F}J for its relative
ideal norm and N(J) = [O_K:J] for its absolute norm. For a totally positive
alpha in O_F, define

    r_K(alpha) = #{x in O_K : x*bar(x) = alpha}.

Factor the ideal (alpha) in F. If a prime p is inert in K, its exponent
must be even for an integral ideal of relative norm (alpha) to exist,
and that exponent forces the exponent of the unique prime above p.
At a ramified prime the lift is also forced. At a split prime
p O_K = P bar(P), with e = v_p(alpha), the possible integral lifts have
exponents (a,e-a), for 0 <= a <= e. Consequently

    r_K(alpha) <= w_K * product_{p split} (v_p(alpha)+1).             (1)

Indeed, every x determines the principal integral ideal (x). For a fixed
principal ideal, any two generators with exact norm alpha differ by an
integral unit u with u*bar(u)=1. Conversely multiplication by every such
unit preserves both the ideal and the exact norm.

In a CM field, all embeddings of a norm-one unit have absolute value one,
so these units are exactly the roots of unity. One elementary form of
Kronecker's argument proves this: the coefficients of the characteristic
polynomials of all powers of such a unit are bounded integers, hence only
finitely many polynomials, and only finitely many possible roots, occur.
Two powers coincide, proving that the unit has finite order.

Neither a class-group obstruction nor a unit-norm obstruction enlarges
(1): both can only discard ideal allocations.

## 2. A general common denominator ideal

Define

    Gamma_J = {gamma in K^* : gamma*bar(gamma)=1 and gamma J subset O_K}.

The map gamma -> gamma J takes Gamma_J to integral ideals with the same
relative norm N_{K/F}J. Each nonempty fiber has exactly w_K elements:
equality gamma J = gamma' J implies that gamma/gamma' is an integral
unit, and its norm is one. Therefore

    |Gamma_J|
      <= w_K * product_{p split}(v_p(N_{K/F}J)+1)
      <= w_K * N(J).                                             (2)

For the second inequality, if q = N_F(p) >= 2, then e+1 <= q^e for
every integer e >= 0. The product of the q^e over split primes is at
most the full ideal norm N(J).

This is an exact bound for every field and every J. It uses no
asymptotic estimate, no class-number estimate, and no assumption that
the ideal allocations are actually principal.

Now let Gamma be any finite family of norm-one elements of K. Its common
integrality domain is the nonzero integral ideal

    J_Gamma = O_K intersection (intersection_{gamma in Gamma} gamma^{-1}O_K).

Suppose nonempty finite sets A,B subset O_K satisfy

    gamma(a-b) in O_K   for all gamma in Gamma, a in A, b in B.

Then A-B subset J_Gamma. Fix b0 in B and a0 in A. We have
A subset b0+J_Gamma; also a0-b and a0-b0 belong to J_Gamma, so
B subset b0+J_Gamma. Thus both colors lie in one coset of the same
ideal, and (2) gives

    |Gamma| <= w_K [O_K:J_Gamma].                                 (3)

The common-integrality requirement therefore carries a lattice index
at least |Gamma|/w_K. Replacing O_K by a common fractional lattice and
clearing denominators gives the corresponding statement there.

## 3. A fixed rational denominator is even more expensive

Let D > 0 be an integer, D = product_p p^{a_p}, and put

    Gamma_D = {gamma in D^{-1}O_K : gamma*bar(gamma)=1}.

This is Gamma_J with J = D O_K, whose relative norm is D^2 O_F.
The exact ideal-allocation bound gives

    |Gamma_D| <= w_K *
       product_{p_F split, p_F|D}(2 v_{p_F}(D)+1).                 (4)

For a rational prime p, write p O_F = product_{p_F|p} p_F^{e_{p_F}},
and let f_{p_F} be its residue degree. Since
sum_{p_F|p} e_{p_F} f_{p_F} = d and

    2 a_p e_{p_F}+1 <= (2a_p+1)^{e_{p_F}}
                     <= (2a_p+1)^{e_{p_F} f_{p_F}},

the product in (4) is at most product_p (2a_p+1)^d. Hence, for D > 1,

    |Gamma_D| / D^{2d} <= w_K c_D^d,                              (5)

where

    c_D = product_{p^{a_p} || D} (2a_p+1) / p^{2a_p} < 1.

For example c_2 = 3/4. This estimate is uniform over all CM fields
of degree 2d, including ramification and varying class groups.

There is also an elementary uniform bound w_K <= 8d^2. The primitive
w_K-th roots of unity have degree phi(w_K) <= 2d. The prime factorization
of phi(m)^2/m shows phi(m)^2 >= m/2: the contribution of any odd prime
power is at least one, and the contribution of the 2-primary part is
at least one half. Thus w_K <= 2 phi(w_K)^2 <= 8d^2.

Consequently the ratio in (5) tends to zero exponentially, up to a
polynomial factor, for every fixed D > 1 as d tends to infinity. A fixed
but enormous denominator has the same conclusion when it is kept fixed
as the degree grows.

## 4. Exact finite-set and lattice stability

There is an additional elementary obstruction to literal invariance.

If a finite set P subset K contains a nonzero element and gamma P subset P,
then multiplication by nonzero gamma is an injective permutation of P.
Some positive power fixes a nonzero member of P, and hence gamma is a
root of unity.

If a full finite-rank Z-lattice L in K satisfies gamma L subset L, the
integer matrix of multiplication by gamma shows that gamma is an
algebraic integer. If gamma is norm-one in the CM sense, all its
conjugates have absolute value one; the argument above makes it a root
of unity. For an O_K ideal J, gamma J subset J already implies
gamma in O_K, by multiplying by J^{-1}.

Therefore a finite window or fixed module cannot be exactly stable
under non-torsion norm-one multipliers. Approximate stability, varying
integrality domains, or varying multipliers for different differences
would need a different argument.

## 5. What this excludes, and what it does not

Equations (2)--(5) disprove a particular optimistic accounting mechanism:
choose many bounded-denominator norm-one multipliers, treat their
multiplicity as a free divisor of an ambient lattice-point count, and
leave the point density unchanged.

In a regular full-window regime, putting both colors in a coset of J
costs the density factor [O_K:J]^{-1}. A common multiplier orbit can gain
at most w_K[O_K:J], so the ideal index cancels in this accounting.
For the product of d complex disks of radius R, passing to the ambient
difference window of radius 2R additionally multiplies volume by 4^d.
The common-index argument does not supply a compensating exponential
gain; w_K is at most polynomial in d.

This paragraph is an accounting obstruction, not a lower bound for an
actual palette. In particular:

* (2)--(5) are exact and valid in preasymptotic regimes.
* A volume or equidistribution estimate for lattice windows is not
  automatically uniform when the field, ideal, and degree vary.
* Large norm multiplicity for one shell does not bound the complete
  cross palette.
* No inference that every finite CM configuration has many distances
  follows from these inequalities alone.

The remaining concrete possibility is nonuniform: for every w in A-B,
use a large family Gamma_w of norm-one multipliers, with the denominator
ideals or split-prime allocations changing with w. A successful
construction must bound the entire set
{(a-b) overline{(a-b)} : a in A, b in B}
and pay for the density, height, and representation constraints of
those varying local conditions. A common expensive denominator ideal
is then not a premise, and (3) cannot simply be reapplied.

## Provenance

This note uses only the elementary ideal-allocation and CM unit arguments
written out above. Its distinction between integral ideal norms and
integral element norms agrees with the earlier audited algebra note,
blob 792611c9be8e13a112b91b18a5207cc6ef40f671, in tharunekam/math-work.
The separate fixed-field asymptotic analysis and its nonuniformity warning
are in blob 4c42d851ddabca22d55d121e3eb9ea3792044efa; they are not premises
of the exact bounds (1)--(5).
