# Checkpoint eleven: another complete root-class exclusion and new all-length bounds

The original JSP-000550 / Erdos 677 conjecture remains open. This checkpoint
proves the all-height exclusion of root class 40 for length-five product
coefficient 6. It also reduces coefficient 2 to one remaining matching cover
and establishes effective height bounds for several separation types at every
length. None of these statements is presented as a complete original solution.
The 28 previously kernel-checked Lean research sources remain unchanged.

## Coefficient six: root class 40 is excluded at every height

The primary [proof](sources/c/ratio6/mask40/MASK40_EXCLUSION.md) starts with the
genus-two curve z^2=9t^6+96t^5-300t^3+96t+324. Its rational Jacobian has rank six:
the certified sextic S-squareclass calculation gives fake Selmer dimension
five, five explicit points span that image, and the infinity difference
supplies the true kernel. The six generators therefore span modulo four.
The original LCM conditions leave root masks 0, 3, 40, 43.

At three the original defect forces the target into the infinity specialization.
On the semistable model over the ramified quadratic extension the two node
classes have order four and their doubles are independent torus classes.
They give the full rational two-primary specialization quotient. The resulting
conditions on the same six coefficients are m1=m4 and m2+m3=m5 modulo four.

Seven is a bad prime and is treated using its resolved model. Its elliptic
normalization has 12 points, its nonsplit torus has order eight, and its
component group has order two. The geometric special group therefore has
two-primary order at most 64. Generic p-adic Jacobian arithmetic and an etale
Abel chart produce 64 distinct images, attaining that bound. A single blowup
resolves the thickness-two node. Complete signed center enumeration, with
the necessary extra congruence at that node, gives fourteen target cells.
Thus this computation uses the correct specialization quotient, rather than
assuming that the singular affine curve is a good-reduction Jacobian.

The [independent implementation](sources/general/review6/REVIEW.md) enumerates
primitive center pairs directly modulo 343. It uses a different odd-degree
hyperelliptic model, separately written Cantor arithmetic, opposite reference
ordinates and higher working precision. It recovers the same fourteen cells,
all six generator images and the full 64-element special group. It also checks
the signed ternary conic coordinates independently. Of 128 parity-compatible
vectors in each mask, the joint conditions retain 32,32,0,32 respectively.
For mask40 the septenary coordinates would have first entry odd and second
entry two, a pair absent from every allowed target specialization.

The root agent ran both the entire primary replay and this independent replay.
Both exited zero, had empty stderr and matched their frozen receipts exactly.
The known overlapping centers (3,4) survive in mask43. Masks0,3,43 and the
complete coefficient-six case remain unresolved.

## Coefficient two: one matching cover remains

The prior all-height exclusion of rootclass4 is retained. In rootclass7,
the [new reduction](sources/general/ratio2/twist7-certificate/TWIST7_REDUCTION.md)
uses the same global rank-four quotient, compatible half coordinates and
rigorous dyadic logarithms. Six matching masks survive the dyadic conditions.
Seven complete good-prime Jacobian reductions and the new ternary conditions
leave only mask13975888 and four coefficient classes modulo24.

The special fiber at three has split and nonsplit loops of lengths four and
two. The 64-element specialization bound is attained. The signed center
enumeration gives 21 cells modulo27; after specialization only 76 signed
logarithm cells modulo243 require examination. Critical-point valuations
bound the loss of precision throughout each cell. The primary first-order
integration and the [independent quadratic integration](sources/c/ratio6/twist7-review/TERNARY_REVIEW.md)
use different multipliers, reference divisors and lifts. They agree on all
76 point-log pairs and all four generator-log pairs modulo81. The independent
replay is scoped to the new ternary argument; it does not independently
reimplement the seven good-prime tables. The root ran the complete primary
sieve and this independent ternary replay, both with exact output matches.

The four classes are the product of {(2,0,1,2),(2,0,1,6)} modulo8 and
{(0,2,1,1),(2,0,1,1)} modulo3. The genuine overlapping centers (7,8), with
t=8/7 and z=-822/343, retain their signed class. These are necessary congruence
conditions, not a classification of rational points. The optional two-prime
infinity witness also replayed exactly. Its proposed covering-orbit argument
is preserved as a research observation and is not a premise of either
exclusion or the one-cover reduction.

## Effective restrictions for every length

Let P_k(n)=product(n+i,1<=i<=k), Delta=m-n, H=m+n+k+1 and b/a=P_k(m)/P_k(n)
in lowest terms. Assume k>=2 and m>=n+k. For any pair, a full prime-power
factor q of either Delta or H satisfies the exact local inequalities in
[PRIME_POWER_SEPARATION.md](sources/search2/original-gap-powers/PRIME_POWER_SEPARATION.md).
The key is to choose the earlier term with maximum valuation at that prime.
If that valuation exceeds the interval length, it is unique; expansion of
the other factors forces a second power of q to divide a small positive
linear combination of the two matched terms. The straight and reflected
matchings give the difference and sum cases respectively.

Under one-way LCM divisibility, the reduced numerator b divides
lambda_k/lcm(k,gcd(lambda_k,Delta)), where lambda_k=lcm(1,...,k).
For equal LCMs the product ab divides that quantity. This follows level by
level from the multiplicity formula for P_k/LCM; a level contributes no
difference if its prime power divides k or Delta. In particular b<=lambda_k/k.

Combining the local inequalities with Rosser--Schoenfeld's explicit bound
lambda_k<exp(1.03883k) proves:

* If Delta or H is a prime power, m<(k+1)exp(2.07766k).
* If either has a prime-power divisor at least its (1/2+eta)-th power,
  m<(1+1/k)exp(1.03883k(1+1/eta)).
* For every fixed t, there is an effectively computable C_t such that for
  every k>t, omega(Delta)<=t or omega(H)<=t implies m<=exp(C_t k^2).

The [few-prime-base proof](sources/search2/original-gap-powers/FEW_PRIME_BASES.md)
constructs a fixed-size osculating polynomial of bounded degree in the later
variable. It uses h=t(t-1)/2+1 and contact s=th+1. Clearing the derivative
denominator is essential; for the selected single prime power its valuation
cost is at most 2^(k-1). If the polynomial evaluates nonzero, contact bounds
the height. If it evaluates zero, its leading form at (1,(b/a)^(1/k)) is
nonzero when the radical degree exceeds t; an algebraic norm gives an
effective lower bound and hence height exp(O_t(k^2)). The smaller radical
degrees occur only at the effectively finite set k<=t log_2(k). For those,
b/a is a proper power, and the polynomial part of the positive Laurent
root gives an effective elementary finiteness argument. No ineffective
Siegel bound is used.

The root agent checked these algebraic arguments and executed the frozen
exact checker: 57,096 disjoint-pair controls, every residue-pair defect
budget through k7, and the contact dimension identities all matched. These
finite controls support implementation accuracy; the symbolic proofs above
provide the unbounded statements. The resulting finite height ranges have
not been exhausted, and arbitrary separations remain open.

## Additional preserved research

The [product-owner contact packet](sources/search2/original-product-owners/CONTACT_BOUND.md)
gives fixed-length cross-gcd bounds. Its 175 exact quintic conic identities
and 2,625 coefficient identities were actually regenerated and checked.
Together with the earlier q<=10^2000 cutoff, they show why the simplest
two-prime-power determinant exclusion cannot finish a genuine surviving
length-five product candidate.

The [near-collision constructions](sources/search2/original-product-owners/NEAR_COLLISIONS.md)
remain distinct: the cyclotomic construction supplies arbitrarily small
prime-power factors and real/p-adic approximation; the continued-fraction
construction supplies inverse-square real precision with fixed local tests.
Neither is an equal-LCM counterexample, and their different strengths are
not asserted simultaneously. The root replay checked all 41 exact controls.

The [three coefficient-six saturation calculations](sources/c/ratio6/POINTED_SATURATIONS.md)
classify rational directions within the saturations of their two known
elliptic generators. They include all torsion translates and use complete
signed projective 173-adic tests. The root replays field algebra, jets,
finite intersections and exact control binding. A global rank upper bound
of two is still missing for the open pointed classes0 and43; class3 is
anchorless. No global direction classification is inferred from the known
subgroups alone.

All earlier proofs, archives and checkpoint-ten publication receipts are
retained. No original Justin submission, acceptance, prize payment or
upstream solution merge is recorded. The same claimed original remains
assigned to w12, with coefficient2, coefficient6 and all-length work divided
among the three research workers.
