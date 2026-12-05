# Four nearby marks obstruct a single affine exponential graph

On December 5, 2026, two independent integer checks established that the
H15 prime p=33287 admits no purely regular affine-graph witness even through
horizon 2 at coefficient 5. The three exact rank requirements are two marks
through 5, three through 40, and five through 240, with the endpoints
included. This applies to all choices of graph parameters and integer lifts.
The H15 witness's full Python verification, including its exceptional marks,
is a separate result. [H15 parameters and exhaustive checks](../README.md)

## Normalizing the field equation

The affine exponential graph used in the packet decodes an integer mark x
as d=v(x+t), where v is a unit modulo p(p−1). Its equation is
d≡g^d mod p, with g a primitive root. Select any occupied anchor x₀.
The graph equation at x₀ has the nonzero field value C=g^{v(x₀+t)}.
At an integer offset n≥0 it becomes

    Gⁿ = 1+s n in F_p,   G=gᵛ,   s=v/C.

Both G and s are nonzero. This equality is necessary for every regular
mark; discarding the primitivity and lift-injectivity requirements only
enlarges the search for small windows. Translating the least mark to
zero preserves the original upper rank bounds. Ruzsa's construction
provides the underlying field graph. [Ruzsa, §4](https://doi.org/10.4064/aa-65-3-259-282)

## Exact check at the H15 prime

At p=33287 the numbers of distinct pairs (G,s) passing the successive
tests are 166417, 181 and 0. Among the 181 lines passing the first two
tests, the largest number of occupied offsets through 240 is four.
For instance G=25167 and s=20981 have offsets 0,4,31,142 in that interval.

* `check_graph_prefix.py` tries every nonzero field element G. For each
  1≤n≤240, the unique possible slope is (Gⁿ−1)/n, since p>240. Grouping
  equal nonzero slopes counts lines, beginning with slopes occurring
  at least once among n=1,…,5.
* `check_graph_polynomials.py` instead reconstructs the possible bases
  from two positive anchors d<n. It intersects
  d(Tⁿ−1)−n(Tᵈ−1) with T^(p−1)−1 by polynomial gcd in F_p, factors
  the resulting squarefree polynomial into linear factors, discards
  zero slopes, and tests the recovered lines directly. The independent
  first count assigns each line to its least positive anchor d and counts
  excluded bases by polynomial gcd. It uses SymPy 1.14.0.

Neither algorithm uses the H15 witness's chosen multiplier, generator,
rotation or exceptional table. The counts establish that at least one
regularity exception, or a different construction, is needed at this
prime and coefficient. They do not determine the minimum number of
exceptions in the full H15 witness.

## A uniform short-interval obstruction

Let L≥3 be an integer. If four integer marks of any normalized exponential
line over F_p lie in some interval of diameter L, then

    p ≤ (6 L³)^(2L).

Indeed, for p≤L the assertion already holds. Otherwise translate the
four marks to 0<d<e<n≤L together with 0, renormalizing at the first mark.
For m=e,n put F_m(T)=d(Tᵐ−1)−m(Tᵈ−1). A normalized solution gives
F_e(G)=F_n(G)=0 and Gᵈ−1=sd≠0.

Suppose the two polynomials have a common complex root z with
zᵈ≠1. The constant term of F_e is e−d≠0, so z≠0. Set
s=(zᵈ−1)/d≠0. At x=0,d,e,n we would have zˣ=1+sx, forcing four
distinct real zeros of the smooth real function

    |z|^(2x) − [1+2 Re(s)x+|s|²x²].

If |z|≠1, its third derivative is (2 log |z|)³ |z|^(2x), which
never vanishes, contradicting three applications of Rolle's theorem.
If |z|=1, it is a nonzero quadratic. For the enlarged class of
nonprimitive bases three marks can occur at arbitrarily large primes:
G=−2, s=−3 gives offsets 0,1,3 for every prime p>3.

Put g_m=gcd(d,m). The roots of F_m among d-th roots of unity are
exactly the g_m-th roots of unity; they have multiplicity exactly two.
At any such root ζ the first derivative vanishes and the second equals
dm(m−d)ζ^(−2). Thus P_m=F_m/(T^(g_m)−1)² belongs to Z[T] and P_e,P_n
are coprime over C. Their integer resultant R is nonzero. In F_p the
denominator at G is nonzero, since g_m divides d and Gᵈ≠1. Hence p
divides R. A constant nonzero P_m causes no difficulty; for p>L its
leading coefficient d stays nonzero.

The power series (1−T^g)^(−2) has coefficient k+1 at exponent kg, zero
elsewhere. Since F_m has just three coefficients each bounded by L,
each coefficient of P_m has magnitude ≤3L(L+1). Its degree is ≤L,
so its coefficient-vector Euclidean norm is ≤6L³. The Sylvester
determinant has at most 2L rows, each with that norm bound.
Hadamard's inequality gives the stated estimate. In particular all
windows of any fixed length contain at most three marks for every
sufficiently large prime, uniformly over field parameters and origins.
For large p the same conclusion holds for L smaller than a sufficiently
small constant times log p/log log p.

## Consequences for field certificates at growing horizons

A single regular Ruzsa component over F_p contains at most p−1 different
marks since each has a different nonzero label. At horizon H≥2 it must
supply 2ᴴ+1 marks. A coefficient-D prefix supplies five marks by 48D.
For integer D≥1 the preceding bound gives

    (2ᴴ+2) ≤ p ≤ (6(48D)³)^(96D).

Consequently D is at least a constant times H/log(2+H) for this
one-component family. The claim concerns the regular graph certificate
class; unrestricted Sidon witnesses may use other constructions.

There is a finite horizon bound for any fixed number r of such
components and K additional marks, under *any* prescribed finite
upper bound for each fixed rank. Choose k so its required 2ᵏ+1
marks exceed K+3r, and let L be that rank's bound. One component
then contains at least four of the marks through L. Its prime is
≤(6L³)^(2L), so its total size has a bound depending only on L.
Remove that component and increase K by the size bound. Iterating
at most r times reduces to a finite total number of marks. This
allows different primes, affine parameters and lifts in every
component and every candidate horizon.

The field equation is classical. Work on modular exponential curves
in short boxes provides related concentration estimates; the
four-point argument here specializes to integer offsets on the same
affine line. This is an obstruction to a certificate strategy rather
than a resolution of Erdős 1191. [Modular exponential curves in
short boxes](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/online/113447/product-of-subsets-of-small-intervals-and-points-on-exponential-curves-modulo-a-prime)
