# Local four-cycle obstruction for balanced semiprimes

Written mathematics, 2026-12-07. No Lean or stock verdict. This is a conditional structural saving, not a proof for all semiprimes or all periods.

## Finite theorem (independent phases)

Let m distinct directions d=pq be products of two distinct primes p,q >= P.
Choose k consecutive terms of each row with independently chosen integer starts.
Assume all selected sites are in a common interval of H slots and H-1<P^3.
A label is a pair (p,a mod p) actually used by a row of direction divisible by p.
Let G be the number of labels. At each occupied site x, make the simple graph
whose edges are the two labels of each row containing x, with only incident
vertices retained. Write z_x for its vertex count, e_x for its edge count,
c_x for its number of unoriented (not necessarily induced) four-cycles.
Let s be the union size, M3=sum_x z_x^3, C4=sum_x c_x.

Then

  sum_x e_x = mk,
  sum_x binom(z_x,3) <= binom(G,3),
  M3 <= 27 binom(G,3) + 8s,

and

  mk <= 2 sqrt(s M3) + 4^(1/4) M3^(1/3) C4^(1/4) s^(5/12).   (1)

Consequently either

  (mk)^2 <= 16 s M3,

or

  (mk)^12 <= 2^18 M3^4 C4^3 s^5.                              (2)

All constants are absolute. The exact alternatives (2) are convenient
integer-only tests. A local four-cycle involves four distinct prime labels:
different residues of the same prime cannot meet at a site. Each fixed
triple of labels occurs at most once, since two sites in their intersection
differ by a multiple of the product of three distinct primes, which exceeds
H-1. The same uniqueness holds for each four-cycle. A pair of labels determines
the period pq, so the graph is simple. The inequality z^3<=27 binom(z,3)+8
holds for every nonnegative integer z.

For a simple graph on z>=2 vertices with e edges, let b_uv count common
neighbors of an unordered vertex pair, N=binom(z,2), S=sum b_uv. Double
counting gives S=sum_v binom(deg(v),2) >= 2e^2/z-e and
2c=sum_{u<v} binom(b_uv,2). If e>=2 z^(3/2), then S>=e^2/z and S>=2N.
Cauchy gives 2c >= (S^2/N-S)/2 >= S^2/(4N). Since N<=z^2/2,
c>=e^4/(4 z^4). For all graphs we therefore have

  e <= 2 z^(3/2) + 4^(1/4) z c^(1/4).

Sum and apply Cauchy to the first term and Holder with exponents 3,4,12/5
to the second. This proves (1). If the first term is at least mk/2, the
first alternative (2) holds. Otherwise raise the resulting second-term
bound for mk/2 to power 12. The resulting multiplier is 2^12 * 4^3=2^18.

## Asymptotic consequence and quantitative obstruction

Suppose X/2<d<=X, H<=Xk, k<=X^(1/3), and P>=c X^beta for fixed
beta>4/9, so H-1<P^3 for sufficiently large X. Assume a Hall-deficient
family, s<m. Necessarily m<=binom(G,2), since a period has a unique label
pair in its chosen row. Thus M3<=13 G^3, and (2) yields either

  k <= 4 sqrt(13) G^(3/2) m^(-1/2),

or

  C4 >= c0 m^(7/3) k^4/G^4.                                  (3)

Here c0=(2^18*13^4)^(-1/3) suffices. The earlier written sparse midpoint
theorem (UniformFourThirds.md, sections 2--5) gives
m >>_eps k^3 X^(-eps) for each eps>0, for a Hall-deficient family in
Xk slots (odd k may be truncated to k-1 for that theorem). More explicitly
k^3 <<_eps X^eps m^(1-eps) <= X^eps m. Combining with (3),

  either k <<_eps X^eps G^(3/5),
  or C4 >>_eps X^(-eps) k^11/G^4.                            (4)

The eps exponents can be made arbitrarily small by choosing the imported
parameter smaller. Thus if G=O(X^g) and C4=O(X^v) for fixed g,v, a Hall
obstruction cannot occur at any k growing faster by a fixed power than

  X^max(3g/5,(v+4g)/11),

provided that maximum is <1/3 and the stated span and prime cutoff hold.
A bound on C4 for the full chosen rows in a window is inherited by every
subfamily: deletion of edges cannot create a four-cycle. The same is true
for the label count. Hence Hall gives matching when these hypotheses hold
for the full family, without assuming it was itself deficient. In an
interval theorem, these hypotheses must be available for each interval
and the chosen rows therein; no assertion for arbitrary phase systems
without them is being made.

For balanced distinct primes p,q in [c sqrt(X),C sqrt(X)] with one phase
per prime (including genuine multiples) we have G=O(sqrt(X)). If all
site graphs are C4-free, a sufficient k is O_eps(X^(3/10+eps)).
If the realized total four-cycle count is O(X^(5/3-delta)) with delta>0,
a sufficient exponent is max(3/10,1/3-delta/11)+eps. In particular a
hypothetical deficient family at k=floor(X^(1/3-eta)), eta<1/30,
has C4 >>_eps X^(5/3-11eta-eps), not just many high-degree sites.
With up to X^gamma phases per prime, g=1/2+gamma, the C4-free case still
gives a polynomial saving for gamma<1/18.

For the wider residual balanced class p,q in
[c X^(18/37), C X^(19/37)] with one phase per prime, g=19/37.
The C4-free sufficient exponent is 57/185+eps (<1/3). A deficient
configuration at k=floor(X^(1/3-eta)) with eta<1/3-57/185 has
C4 >>_eps X^(179/111-11eta-eps).
Prime squares, which are not edges of a simple graph here, may be handled
separately by the earlier sparse midpoint theorem; there are O(sqrt(X))
such periods in a dyadic band. This does not address the pure-prime
residual class.

The result is a quantitative reduction to a bound on *realized* four-cycles,
rather than the four-cycles of the entire potential label graph. CRT alone
gives C4<=O(G^4), which is not sufficient at the target exponent.
A dense potential graph can have many cycles at one site (for instance,
all selected rows through a common site); the present argument does not
exclude this or prove the needed general bound. The local common-span
hypothesis is essential to the triple-label uniqueness proof. No global
independent-placement or unrestricted modular theorem is claimed.

## Remove the high-concurrency sites before counting cycles

The preceding obstruction can be strengthened to exclude concentration of
all the required four-cycles on a few highly concurrent sites. Put I=mk
and Z=ceil(2 M3/I). Remove all sites with z_x>Z. Since
e_x<=z_x^2/2<=z_x^3/(2Z) on the removed sites, the number of removed
incidences is at most M3/(2Z)<=I/4. Let C_low be the four-cycle count on
retained sites, and I_low their total incidences. Then I_low>=3I/4.
The graph inequality (1) applies to these sites alone (it only used
the incidence sum, not the row length). Consequently either

  I^2 <= 64 s M3,

or

  I^12 <= 2^30 M3^4 C_low^3 s^5.                              (5)

Indeed the alternatives (2) for the retained sites, using I_low>=I/2,
give (5) on replacing their s and M3 by the original upper bounds.
In the second alternative, the same asymptotic lower bound as (4)
holds for C_low instead of C4. The simpler constants in (5) cost no
exponent.

For balanced primes and bounded phases (G=O(X^(1/2)), at
k=floor(X^(1/3-eta)), 0<eta<1/30, a deficient family must therefore have
C_low >>_eps X^(5/3-11eta-eps) four-cycles at sites with at most

  Z <<_eps X^(1/6+4eta+eps)

incident labels, by the sparse midpoint lower bound on m. Each such
site has at most 3 binom(Z,4) <= Z^4 unoriented four-cycles. It follows
that at least

  >>_eps X^(1-27eta-eps)

distinct occupied sites must themselves contain a four-cycle with at most
Z incident labels (relabel the arbitrarily small eps). Thus the required
cycle structure is spread among polynomially many sites, even when a
single aligned site contains every label in the global graph.
This is a necessary obstruction, not a proof that such configurations
cannot exist. The exponent for the number of sites is informative for
eta<1/27, including the entire stated range. No extra hypothesis on
phases is used beyond the label count bound.

## Exact arithmetic audit

The companion checker exhausts all simple graphs on up to six vertices,
then tests dense graphs large enough to activate the four-cycle inequality,
and actual arithmetic rows in short common windows with signed offsets,
multiple phases and aligned starts. It verifies the two exact alternatives
in (2), the graph cycle identity and the CRT triple/four-cycle uniqueness.
This is a finite computational audit of the new finite theorem only, not
a proof of the imported asymptotic estimate or Lean acceptance.
