# An actual distance obstruction at small CM house, including radius two

Status: ordinary mathematics, not Lean. These are lower bounds for the
actual Euclidean cross-distance palette, not estimates for a proposed
upper-bound certificate. They do not resolve the unrestricted problem,
the entire radius-two threshold, or radii greater than two.

Let K/F be a CM quadratic extension with [F:Q]=d. Write

    P_R(K) = {x in O_K : |sigma(x)| <= R at every complex embedding}.

View points in the Euclidean plane through one fixed embedding of K.
Let A,B be disjoint subsets of P_R(K), each of size n, and D(A,B) their
set of distinct Euclidean cross distances. Statements about a single
pin are valid also when the other color is unrestricted as specified.
We suppose n>=2 when selecting a nonzero pin.

## 1. Every fixed house radius R<2 forces linearly many distances

For x in P_R(K), put alpha=x bar(x). This is a totally nonnegative
algebraic integer in F and every conjugate belongs to [0,R^2].
For R<=2, every root zeta of

    T^2 - (alpha-2)T + 1

is an algebraic integer all of whose conjugates have absolute value
one. Thus zeta is a root of unity. For completeness, the monic integer
characteristic polynomials of all powers of such an element have
uniformly bounded coefficients, so two powers coincide. Consequently

    alpha = 2+zeta+zeta^(-1) = (1+zeta)(1+zeta^(-1)).                (1)

If R<2, the order m of zeta cannot be 1. The primitive m-th roots
are conjugate, so the largest real conjugate of alpha, for m>=2, is
2+2 cos(2 pi/m). Therefore

    4-R^2 <= 4 sin^2(pi/m) <= 4 pi^2/m^2,
    m <= 2 pi / sqrt(4-R^2).                                       (2)

The number C(R) of possible values of alpha in the chosen embedding
is at most the sum of phi(m) over the integers in (2), hence is
O(1/(4-R^2)) with an absolute constant (use phi(m)<=m).
The entire point window lies on these C(R) origin-centered circles,
counting radius zero as a singleton.

Pin any nonzero b in B. Each distance circle about b meets an
origin-centered circle in at most two points, since their centers
differ. Thus

    |D(A,B)| >= n/(2 C(R)) >= c (4-R^2) n                            (3)

with an absolute c>0, independent of K,d and n. The opposing B
need not lie in P_R for this particular argument, provided it has
a nonzero pin. For fixed R<2 this is a linear palette obstruction.

For R<1 there is no nonzero point, by the absolute integer norm.
For 1<=R<sqrt(2), (2) or direct inspection of the cosine bound
allows only alpha=0,1. Every nonzero point then has all conjugates
on the unit circle and is a root of unity.

## 2. Radius R=2: separate sums of two roots and prime-power shells

Let U be the set of all sums xi+eta of two complex roots of unity.
This includes 0.

Write theta=-zeta in (1). If theta=1 then x=0. Otherwise put
L=K(theta), so that

    alpha = (1-theta)(1-theta^(-1)).

If 1-theta is an algebraic unit, x/(1-theta) is an algebraic integer
in L and has every complex conjugate of absolute value one. Hence
x/(1-theta) is a root of unity and x is in U. This exact calculation
does not assume that every norm-lift ideal is principal.

For a root theta of order M>1, the absolute norm of 1-theta in
Q(theta) is Phi_M(1). This equals p when M=p^a is a prime power,
and 1 otherwise. To see the evaluations directly, for prime powers
use Phi_(p^a)(T)=(T^(p^a)-1)/(T^(p^(a-1))-1); then apply
product_{h|M,h>1} Phi_h(1)=M and induction on divisors for the other M.
Thus every threshold point outside U is on a prime-power shell

    |x|^2=(1-theta)(1-theta^(-1)),   ord(theta)=p^a.                 (4)

Equation (4) is a necessary description of the remaining points.
Some points on these exceptional shells may also belong to U; this
overlap can only improve the upper bounds used below. M=2 gives the
one exceptional radius 2; it will be counted separately.

## 3. Every circle about a nontorsion, nonzero pin contains <=67
##    distinct points of U

Here a "nontorsion" pin means simply b not a root of unity; it can be
any complex number. Fix b not in {0} union mu_infinity and r>=0.
A point xi+eta in U at distance r from b gives a torsion solution of

    f(X,Y)=(X+Y-b)(X^(-1)+Y^(-1)-bar(b))-r^2=0.                   (5)

The support lies in the hexagon with vertices
(1,0),(1,-1),(0,-1),(-1,0),(-1,1),(0,1), of area 3.
We use Beukers and Smyth, "Cyclotomic points on curves", section 4.1,
main theorem, printed page 7:
https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf
Their theorem applies to complex Laurent-polynomial coefficients. It
bounds the number of root-of-unity pairs by 22 times the Newton-polygon
area unless the polynomial has a binomial factor defining a torsion
coset. This is an external ordinary theorem, not an audited Lean lemma.

Classify the torsion cosets in (5). Parameterize an irreducible such
coset by (X,Y)=(xi_0 t^u,eta_0 t^v), with xi_0,eta_0 roots of unity,
integer exponents u,v not both zero. If (5) vanishes on it, the Laurent
polynomial g(t)=xi_0 t^u+eta_0 t^v-b has constant absolute value r
for |t|=1. A nonzero Laurent polynomial of constant modulus on the
unit circle is a monomial: if it had distinct smallest and largest
exponents, the Fourier coefficient in their positive difference in
|g|^2 would be the nonzero product of the extreme coefficients.

If u,v are distinct and nonzero, the three exponents u,v,0 produce
three nonzero terms and this is impossible. If exactly one is zero,
g is a monomial only if b is the corresponding fixed root of unity,
also excluded. Finally if u=v!=0, g is a monomial only if
xi_0+eta_0=0, since b!=0. The identically zero case gives no new
possibility for such a b. Thus the only possible varying torsion
coset is Y=-X. Every point on it maps to the single sum 0.

Remove the full binomial factor for this coset, if present. No other
torsion-coset factor remains. The remaining Newton polygon has area
at most 3: Newton polytopes add under products, and a translate of
each summand lies inside their Minkowski sum. The cited theorem now
gives at most 66 torsion pairs on the remainder. Restoring the one
possible sum 0 shows that

    #{z in U : |z-b|=r} <= 67.                                      (6)

This holds for every such b and r, without a bound on root orders.
In particular, if a positive fraction of A belongs to U and B has
a pin outside {0} union mu_infinity, then (6) gives linearly many
distinct cross distances. If all of B belongs to {0} union mu_infinity,
pin any nonzero a in A instead: B lies on one unit circle plus the
origin, giving at least (n-1)/2 cross distances. This handles the
exceptional pin case without a torsion-point estimate.

## 4. Arithmetic size of the exceptional shells

For M=p^a>=3 define E_M=Q(theta+theta^(-1)) and h_M=phi(M)/2.
It is a subfield of F whenever this shell occurs, since it is
generated by alpha=2-theta-theta^(-1). The norm of alpha from E_M
to Q is p. Indeed Q(theta)/E_M has degree two, the norm of 1-theta
down to E_M is alpha, and its absolute norm is Phi_M(1)=p.
Thus the norm of (alpha) from F to Q is p^(d/h_M).

For any fixed nonzero alpha, the number of integral x of exact
relative norm alpha is at most w_K times the number of relative
ideal-norm allocations. At each split prime of F the latter has
v_p(alpha)+1 choices, and at every other prime at most one.
Since e+1<=q^e for q>=2, the total number of choices is at most the
absolute ideal norm of (alpha). Each nonempty principal-ideal
generator fiber has exactly w_K roots-of-unity multiples. Hence

    #{x in O_K : x bar(x)=alpha} <= w_K p^(d/h_M).                  (7)

Here w_K<=8d^2 since phi(w_K)<=2d and phi(m)^2>=m/2. The latter
inequality follows prime factor by prime factor in phi(m)^2/m.
The bound is valid even if most norm ideals have no generator of
the desired norm.

For fixed p, the E_(p^a) form a nested chain. For different p, the
maximal fields in these chains are linearly disjoint: their ambient
cyclotomic fields have coprime conductors and the degree of their
compositum is the product of the cyclotomic degrees by multiplicativity
of phi. Their real subfields inherit linear disjointness. Thus the
product of the degrees h_p of the maximal fields present is <=d.
There are only finitely many possible orders: phi(p^a)<=2d implies
p^a<=4d, since phi(p^a)>=(p^a)/2.

For one p, shell order p^a contributes at most h_(p^a) distinct
radii (the conjugates of alpha). The positive degrees grow by factor
p along the chain, taking 2^a only from a>=2. Their sum is <=2h_p.
The h_p>=2 have sum at most their product (including the case of
one such integer); degree 1 can additionally occur only for p=2,3.
We obtain at most

    2d+5 distinct exceptional radii, including M=2.                 (8)

This is a bound on the number of radii; (7) bounds the number of
points on each given radius.

For H>0 call a shell M>=3 low if h_M<=H log p. In each p-chain the
low degrees again form an initial segment of available degrees.
Let g_p be the greatest low degree present for that p, when any.
As before their product is <=d. For p>=5 one has
p<=((p-1)/2)^3<=g_p^3. Thus summing over the primes with low shells,

    sum_p log p <= 3 log d + log 6.

The total radius count in low shells plus the one M=2 radius is <=

    J(H,d) = 1+2 H (3 log d+log 6).                                 (9)

Each remaining shell has h_M>H log p, so (7) and (8) show that all
such radii together account for at most

    (2d+5) w_K exp(d/H) <= 56 d^3 exp(d/H)                           (10)

integral points in the entire window. No lattice occupancy or
field-uniform norm asymptotic is used.

## 5. Actual threshold palette bound

Suppose n >= (112 d^3)^2 and put H=2d/log n. By (10), the total number
of points on the remaining high-degree exceptional shells is <=n/2.
Consequently at least n/2 members of A belong to U or to one of the
at most J(H,d) origin-centered low-shell circles (including radius 2).

If B has a pin b outside {0} union mu_infinity, (6) gives at most
67 points of U on any fixed circle centered at b. Each low-shell
circle contributes at most two more, since b!=0. Therefore

    |D(A,B)| >= n / (2(67+2 J(H,d))).                               (11)

If B has no such pin, the earlier (n-1)/2 argument is stronger.
In particular with absolute constants, throughout this range

    |D(A,B)| >= c n / (1 + d log(2d)/log n).                        (12)

For families with log n >= c_0 (d log(2d))^(2/3), (12) implies
|D(A,B)| >= c_1(c_0) n/sqrt(log n) eventually. No threshold-window
construction of that size can provide the desired little-o bound.

If log n>=epsilon d for fixed epsilon>0, there is the stronger
linear conclusion. Choose H=2/epsilon, independent of d. Low orders
p^a then form a finite set depending only on H, since
p^a/4<=h_M<=H log p<=H log(p^a). Thus these shells give a bounded
number of circles independent of d; (10) is o(n) as d grows. Equation
(6) and the circle-intersection argument yield |D(A,B)|>=c_epsilon n.

These are actual palette lower bounds. The unresolved portion even
of R=2 consists of configurations sparse relative to the field degree,
with a substantial component outside the two-root sums and no fixed
bound on the prime-power orders needed to cover it. The present
argument does not convert (12) into a uniform bound independent of d
there. For R>2, the root-of-unity reduction (1) already fails in
general. Absolutely no solution of Erdős 661 or root-level Lean proof
is claimed.
