# Checkpoint twelve: polynomial-height exclusion and global arithmetic structure

The original JSP-000550 / Erdos 677 conjecture remains open. This checkpoint
adds a proof that possible disjoint one-way LCM divisibilities eventually
lie above every fixed polynomial in their interval length. It also records
new centered divisibilities, the precise known coefficient-six Selmer
subspaces, and a rank obstruction to classical relative Chabauty for
coefficient two. All 28 previously kernel-checked Lean research files and
the complete coefficient and root-class exclusions remain preserved.

## Every fixed polynomial height is eventually excluded

For every fixed A>0, only finitely many triples n>=0,k>=1,m>=n+k satisfy
m<=k^A and M(m,k)|M(n,k). Equivalently, for every epsilon>0 every such pair
at sufficiently large height must satisfy k<m^epsilon. This is stronger
than the previous single power restriction but leaves fixed lengths and
all heights growing faster than every fixed polynomial unresolved.

The [full proof](sources/search2/original-polynomial-range/POLYNOMIAL_RANGE.md)
first separates each fixed rational linear combination vm-un from zero
by a power of k. It selects one residue class of later entries modulo u,
bounds their LCM from below, and transfers its maximal prime powers into
a short interval around vm-un. A uniformly proved reciprocal-prime sum
estimate then gives two-dimensional equidistribution over primes between
2k and 3k. One fixed rectangle supplies a prime dividing a later entry
and none of the earlier entries.

The root checked the complete arithmetic and analytic proof, including
subintervals, all derivative-test terms, Vaughan ranges, close pairs,
coefficient bounds, endpoint terms and the torus boundary. The root also
opened the two primary analytic papers and checked their exact statements.
See [independent review](sources/root/POLYNOMIAL_RANGE_REVIEW.md) and the
[actual replay receipt](sources/root/checkpoint12-replay/polynomial.receipt.json).
The finite checker is implementation evidence, not a substitute for the
unbounded proof. No numerical exceptional threshold or novelty is claimed.

## Two diagonal periods and common center factors

Let Delta=m-n, H=m+n+k+1, lambda_s=lcm(1,...,s), and b/a=P_k(m)/P_k(n)
in lowest terms. The reduced defect numerator and denominator have product
dividing Q=lambda_k/lcm(k,gcd(lambda_k,lcm(Delta,H))). One-way LCM
divisibility implies b|Q, while equal LCMs imply ab|Q. This uses both
translation and reversal to remove prime-power levels from the defect.

For even k, let g=gcd(2n+k+1,2m+k+1) and d=gcd(g,lambda_(k-1)). Then
(g/d)^2 divides b-a. Under one-way LCM divisibility, g<lambda_k.
For odd k>=3 use ordinary centers x=gq,y=gr and d=gcd(g,lambda_((k-1)/2)).
Then (g/d)^2 divides bq-ar>0, and q>(x^2/(lambda_((k-1)/2)^2*b))^(1/3).
The proof pairs the centered factors and compares them in each p-adic
local ring. The root reviewed the argument and replayed 305,775 defect
budgets and 252,351 disjoint centered congruences, including 19,462
nontrivial square divisors. These are necessary conditions, not exclusions
of every remaining pair. [Proof](sources/search2/original-center-parity/CENTERED_CONGRUENCE.md).

## Coefficient six: the unramified twist and exact constructed subspaces

The class-3 quadratic character over the degree-15 pair field is nontrivial,
positive at all real embeddings, split at every place over 2,3,5,7,71,2141,
and unramified elsewhere. Its quadratic extension is therefore everywhere
unramified and split at those places; the corresponding S-class group has
even order. The class-3 quartic is everywhere locally soluble. None of
this establishes a global point or rules one out.

The [proof](sources/c/ratio6/mask3/CLASS3_UNRAMIFIED.md) identifies the common
2-torsion cohomology and proves Sel2(E0)=Sel2(E3) and Sel2(E40)=Sel2(E43).
Four explicit classes b,h0,h40,h43 are independent. Complete native
seven-adic projective quartic tests determine the intersections with
their four-dimensional span U exactly:

* U intersect Sel2(E0)=U intersect Sel2(E3)=span(b,h0).
* U intersect Sel2(E40)=U intersect Sel2(E43)=span(b,h40,h43).

In particular Sel2(E43) has dimension at least three, so bare 2-descent
cannot supply the desired rank upper bound of two. The actual rank is
not determined. This corrects the practical rank target in earlier
research checkpoints without changing their proved subgroup statements.
The three natural Brauer symbols give no exclusion on the admissible
rational cylinders; the genuine explicit Cassels--Tate partner h0 pairs
trivially with b. Other Selmer classes and higher descents remain open.

The root replayed both the complete main packet and the transfer addendum,
with zero exits, empty stderr, stable source hashes and byte-identical
outputs. Their timings were 30.42 and 37.08 seconds. A separate targeted
missing-class search packet is preserved as worker discovery evidence.
Its finite no-hit result is not an insolubility theorem and was not
independently rerun by the root.

## Coefficient two: why the simplest Prym rank shortcut fails

For the plane quintic F(y)=2F(x), F(s)=s(s^2-1)(s^2-4), the anti-invariant
Prym variety has dimension four. Four explicit grid-point difference
classes have independent formal logarithms at both 7 and 11. The complete
divisor-space computations over Z/p^2 have unit pivots and checked module
ranks, and use a common nonspecial degree-six Abel chart. The selected
determinants are 1 modulo 7 and 10 modulo 11. Thus the Prym has rational
rank at least four and full-dimensional local closure at those two primes.
Combined with the established quotient rank four, Jac(C) has rank at
least eight. There is no upper rank claim and no new center exclusion.

The root reviewed the divisor-space and formal-layer argument and reran
the complete finite-order and both tangent computations, with exact
outputs and empty stderr. [Proof and scope](sources/general/ratio2/prym-work/PRYM_RANK.md).
This rules out the rank<dimension hypothesis for the simplest relative
linear Chabauty approach; it does not rule out other methods.

## Actual Brave/Magma calculations and prior work

The saved [calculation records](sources/root/magma-brave/) contain exact
inputs, visible transcripts, versions, seeds and hashes. Four length-six
elliptic quotients returned rigorous rank bounds [3,3] and trivial torsion.
This removes a hoped-for rank-zero shortcut, not all length-six points.
Two initial elliptic Selmer/rank runs and two materially changed integral
or staged runs failed or reached the service time limit without a rank
upper bound. The staged coefficient-two run identified its known
degree-45 absolute field but produced no class group or Selmer dimension.
GRH-marked runs were exploratory and contribute no unconditional result.
The first explicit Selmer conic passed its determinant check but failed
inside Magma's conic solver; it returned no point. Errors and timeouts
are retained as such and never counted as accepted checks.

The coefficient-two genus-two quotient and its rank-four observation
already appear in the 2013 MathOverflow discussion by Paul Monsky and
François Brunault, with related finite-point observations by Joro and
Noam Elkies: https://mathoverflow.net/questions/128036/ . Our model changes
to Monsky's by t=2/s,u=4z/s^3. No claim of novelty is made for that quotient,
its known rank or those known points. Our independent computational
certificates retain their stated scope. The original problem has no
complete submission, organizer acceptance, prize award or upstream merge.
