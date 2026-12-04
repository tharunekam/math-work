# The length-five product ratio 4/3 is excluded at every height

## Exact scope

Let `M(n,5)=lcm(n+1,...,n+5)` for natural numbers `n`, and let
`P(n,5)=(n+1)...(n+5)`. There are no natural numbers `n,m` satisfying

    n+5 <= m,    M(n,5)=M(m,5),    3 P(m,5)=4 P(n,5).

This is one complete coefficient case of JSP-000550 / Erdős 677. The
other six length-five ratios and the original assertion for arbitrary
positive lengths remain unresolved in this research. The complete case
below has mathematical and independently replayed computer-algebra
certificates. Its number-field descent and rational-point classification
have not been formalized end to end in Lean. No organizer acceptance,
prize award, or upstream complete-solution merge is claimed.

## 1. From an original collision to one curve

Write `x=n+3`, `y=m+3` and `F(z)=z(z²−1)(z²−4)`. These centers satisfy
`x>=3`, `y-x>=5` and `3F(y)=4F(x)`. The quotient of a five-term product
by its LCM is in `{2,4,6,8,12,24}`. This finite-defect theorem and the
seven resulting product equations are already kernel checked in
`lean/IntervalDefect.lean`.

The ratio 4/3 forces the two defects to be exactly 6 and 8. Counting
multiples of powers of 2 and 3 in a centered interval gives

    x odd, 3 does not divide x;    y = 2 mod 4, 3 divides y.

Set `t=y/x`. The product equation implies that

    D(t)=81t⁶+192t⁵−600t³+192t+144

is a rational square. The reviewed norm reduction factors this sextic
over `Q(sqrt(-5))`, then passes to the field `L` defined by

    z⁶−6z⁴−6z³+54z²−12z+14.

Its discriminant is −260640000 and its signature is (0,3). The
certified S-squareclass group, for all primes over `{2,3,5,7,181}`,
has dimension 18. Exhaustive necessary local tests, with the original
defect congruences above, leave only mask 197633 out of 262144 classes.
Two separate reviews checked this reduction; the small five-disk
certificate is sufficient for the final class selection.

For completeness the curve is specified as follows. With `i²=-5`, put

    H(T)=T³+(32+20i)T²+(−1512−216i)T−2916−11664i.

Let η be the fixed root in L and put `Q(T)=H(T)/(T−η)`. Set
`δ=Q_hom(486,17)` and write
`conjugate(H)(η+z)=c0+c1 z+c2 z²+z³`. The one remaining curve is

    E: Y²=X³+δ c1 X²+δ² c0 c2 X+δ³ c0².

An original collision supplies an L-point with rational direction
`T=η+δ c0/X=27t`. No search bound on x or y is used here. The exact
field coordinates, selected squareclass, and maps are in the frozen
norm-reduction packet.

## 2. An unconditional rank of four

The degree-18 field M of a nonzero two-torsion abscissa is the quadratic
extension `F(sqrt(-5))` of an explicit degree-nine field F. The
Minkowski bound for F is below 190000. Exact equality of principal and
prime ideal Hermite normal forms was checked for all 17140 prime ideals
up to that bound. This proves `h(F)=1`; a provisional BNF supplies
candidate generators but does not supply an unproved class-number
assumption. The primary agent repeated all 17140 equalities in a fresh
process.

The ambiguous S-class formula, applied to M/F, has numerator 64 and
denominator twice the S-unit norm index. Five explicit S-units give
independent local norm-character columns, so the index is at least 32.
The ambiguous class number is therefore one. A nontrivial 2-primary
part would have a nonidentity fixed element under the involution;
thus the S-class group of M has odd order. The formula used is the
trivial-modulus, C=D=0 specialization of Li–Yu, Theorem 2.1:
https://doi.org/10.5802/jtnb.1133 . The primary agent read the original
theorem and checked this specialization.

Consequently M(S,2) has dimension 42. Forty-two explicit elements
are checked to have even valuations outside S, and independent
valuation/residue characters prove they form a basis. The norm kernel
has dimension 24. At all 15 relevant places of L, actual local-point
Kummer witnesses span the theoretical local image dimension. The full
local restriction has codimension 38 in the global 42-dimensional
space. Hence the 2-Selmer dimension is four, giving rank at most four.
The local witnesses certify complete images; failure of a randomized
search is never treated as a local obstruction. An independent
number-field-only implementation reproduced the global and local
linear algebra, and the primary agent repeated that implementation
with byte-identical recorded results.

There are four exact global points P,H,R,S. Here P has direction 18/17
and `2H=P+Q`, where Q has direction 6. The third point was found on
a smaller integral model; the fourth was found on a remaining
2-covering. Their masks in the certified 42-dimensional space are

| Point | Kummer mask |
|---|---:|
| P | 575536378881 |
| H | 1460295566336 |
| R | 2800318678153 |
| S | 3272775828481 |

Their sixteen binary combinations are exactly the certified Selmer
group. A separate p-adic logarithm minor is 70 modulo 449 and also
proves independence. Thus E(L) has rank exactly four. The four points
generate a subgroup of finite index; a full integral basis is not
needed in the next argument.

## 3. Complete rational-coordinate classification

At 449 the field has six embeddings in Q_449, the curve has good
reduction, and all six reduction orders are prime to 449. For any
point A define the normalized logarithms
`L_i(A)=log([N_i]A)/(449 N_i)`. They are integral homomorphisms.
Since the four points span E(L) over Q, every global A has a common
rational coefficient vector m with `L_i(A)=L_i·m` at all six
embeddings. The unit four-by-four minor forces `m` to lie in Z_449⁴.
This step includes torsion translations and every finite-index coset.

The calculation enumerates all 2772 points on the six reductions,
including their elliptic origins. It uses T on finite target disks
and 1/T on the target disk at infinity. The 19 common target residues
give 1156 tuples. Smooth local translation gives, to the required
precision, the Taylor expression

    (φ_i(A)-r)/449 = c_i+d_i u_i+449 e_i u_i² mod 449²,
    u_i=L_i·m−L_i(B_i).

All 806412 first-level coefficient vectors are enumerated. The next
digit leaves precisely four tuples, which are the signed points
P,−P,Q,−Q. Each surviving tuple has a unit rank-four difference
Jacobian. Comparing a hypothetical further point with its matching
control and taking the first nonzero digit of their coefficient
difference then gives a contradiction to this unit minor. If their
coefficient difference is zero, injectivity of the formal logarithm
on the kernel of reduction gives equality. This proves uniqueness at
arbitrary depth; the conclusion is not a finite-height point search.

The primary GP output is reproduced by independent Python integer
arithmetic with division polynomials: all 2772 Taylor rows and all
24 generator logarithms agree. The primary agent repeated that replay
and the exhaustive intersection. A second implementation uses chord
addition, providing an independent check of the local logarithms.
The full proof and exact Taylor formulas are in `RANK_FOUR.md`.

## 4. Return to disjoint integer intervals

For x≥3 and y>x, `F(z)/z⁵=(1−1/z²)(1−4/z²)` is increasing.
Therefore `1<y/x<(4/3)^(1/5)`, which excludes direction 6.
At direction 18/17 write `(x,y)=(17g,18g)` with positive integer g.
The exact identity

    3F(18g)−4F(17g)=−28g(g²−1)(383g²−2)

forces g=1. Its centers differ by one, contrary to disjointness.
This completes the stated coefficient case.

This final integer-lift step is also kernel checked in
`lean/FourThirdsIntegralLift.lean`. Its theorems force starts 14 and 15
at direction 18/17, exclude direction 6, and deduce overlap from their
disjunction. The source adds no elliptic-classification axiom. The
complete descent and rational-coordinate argument remain separately
verified by the mathematical and computer-algebra certificates above.

## Verification and next obligation

The replay receipts in `root/global43-replay/` distinguish exact
computer-algebra checks from Lean kernel checks. The frozen manifests
bind the rank proof, explicit points, algebraic maps, all residue
data, exhaustive enumeration, independent reviews, and runtime pins.
The earlier reduction and historical subgroup calculations retain
their original narrower statements; this assembly supplies the
subsequent complete-case conclusion.

The remaining length-five product ratios are 3/2, 2, 3, 4, 6 and 12.
There is no inference here from the 4/3 curve to their rational points,
or from length five to general k. A full Justin submission requires
the original target to be solved and the current organizer rules to
be satisfied before filing.

## Reading and replay map

- [Global 2-Selmer proof](sources/general/rank43/SELMER.md)
- [Four exact independent points](sources/general/rank43/RANK_FOUR.md)
- [Complete rational-coordinate proof](sources/c/chabauty43_higher/RANK_FOUR.md)
- [Independent global review](sources/search2/rank-review/global-certification/GLOBAL_REVIEW.md)
- [Independent rank-four review](sources/search2/rank4-review/REVIEW.md)

The `sources/` tree preserves the original research layout. Run the commands
in these notes from its root, or extract `../reproduction/rank-four-sources.tar.gz`
over the previous two source archives. The frozen historical rank-two notes
describe their earlier subgroup theorem. The complete rank-four proof above
supersedes their open full-curve obligation. Runtime binaries and compiled
Lean objects are not included.
