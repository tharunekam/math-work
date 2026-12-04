# Fixed algebraic-unit polar grids have linearly many cross distances

Author: w32 / pr_audit.
Date: 2026-12-04.
Status: ordinary mathematical proof. claim_audit independently checked the conjugate bounds, multiplicity count, good-exponent count, and dyadic overlap. No Lean verification or novelty claim.
This is an actual finite-distance obstruction for a specified family, not an arithmetic-envelope estimate.

## 1. Statement

Fix an infinite-order algebraic unit epsilon in C with |epsilon|=1. There is a positive constant c_epsilon such that the following holds for every integer L>=1 and every finite nonempty set C of positive rational numbers.

Put r=|C|, n=rL, and
  A={c epsilon^i:c in C,0<=i<L},
  B={c epsilon^j:c in C,L<=j<2L}.

Then A and B are disjoint, each has n points, and
  |Delta(A,B)| >= c_epsilon n.                        (1)

There is no restriction on the number, height, ratio, or spread of the rational radii. The exponent blocks may be arbitrarily long. The constant depends on epsilon, so this does not by itself give a bound uniform over a sequence of different units.

The proof gives the explicit choice
  c_epsilon=1/(M K),
where M and K are defined below from one expanding conjugate and the physical chord |1-epsilon|.

## 2. An expanding conjugate and irrational traces

Some conjugate omega of epsilon satisfies lambda=|omega|>1. Otherwise all powers epsilon^j would be algebraic integers of bounded degree with every conjugate of absolute value at most one. Their monic minimal-polynomial coefficients would belong to a fixed finite set, by the elementary symmetric-function bounds. Thus only finitely many powers could occur, contradicting infinite order.

Choose an embedding sigma:Q(epsilon)->C with sigma(epsilon)=omega. This embedding need not be real.

For every t>=1 define
  tau_t=epsilon^t+epsilon^(-t).
This is a real algebraic integer in [-2,2]. It is irrational: if rational, it would be an integer in {-2,-1,0,1,2}, and the roots of X^2-tau_t X+1 in each of those five cases are roots of unity. Then epsilon itself would be torsion.

For positive rational c,d, define the squared distance
  z_t(c,d)=c^2+d^2-cd tau_t.                           (2)
For a fixed t, equality of two such values forces equality of the rational coefficient and constant term:
  cd=c'd',
  c^2+d^2=c'^2+d'^2.
Positivity then fixes c+d, so the unordered radius pairs coincide.

Thus at fixed t there is exactly one unordered radial pair for each attained squared-distance value.

## 3. Exponential growth after applying a conjugate

Set
  W_t=|omega^t+omega^(-t)-tau_t|.
From |tau_t|<=2 and lambda>1,
  lambda^t-lambda^(-t)-2 <= W_t
      <= lambda^t+lambda^(-t)+2.

Let
  T=ceil(log(6)/log(lambda)).
Since T>=1, every t>=T has lambda^t>=6 and lambda^(-t)<=1. Consequently
  (1/2)lambda^t <= W_t <= (3/2)lambda^t.              (3)

Applying sigma to (2), while sigma fixes the rational radii, gives the exact identity
  |sigma(z_t(c,d))-z_t(c,d)|=cd W_t.                  (4)

There is no requirement that sigma(z) be real. Ordinary complex absolute values suffice.

## 4. Bounded multiplicity in a dyadic radius band

Fix a dyadic band [R,2R), with R>0, and restrict c,d to it. Then
  R^2 <= cd < 4R^2.

Suppose a squared-distance value z is represented at two exponents s,t>=T. By (3) and (4), the same positive number |sigma(z)-z| lies between
  (1/2)R^2 lambda^t  and  6R^2 lambda^t,
and likewise for s.

Taking the largest and smallest represented exponents gives
  lambda^(t_max-t_min) <=12.
Hence at most
  floor(log(12)/log(lambda))+1
late exponents can represent z in this band.

There are at most T-1 early positive exponents. Since each fixed exponent has at most one unordered radial pair, every z has at most
  M=T+floor(log(12)/log(lambda))                       (5)
preimages among pairs (positive exponent, unordered radii in this band).

If |sigma(z)-z|=0, there are no late representations, so the same bound remains valid.

This multiplicity bound is independent of the radial band's location, its number of radii, and the exponent-block length.

## 5. Many cross differences have a chord bounded away from zero

Put
  delta=|1-epsilon|>0.
Every exponent difference t in 1,...,2L-1 is attained by a pair of indices i,j in the two adjacent blocks.

Let
  G={t in 1,...,2L-1: |1-epsilon^t|>=delta/2}.
Then |G|>=L.

Indeed t=1 is good. Divide the other 2L-2 exponents into pairs
  (2,3),(4,5),...,(2L-2,2L-1).
For each pair t,t+1, the triangle inequality gives
  delta=|epsilon^t-epsilon^(t+1)|
       <=|1-epsilon^t|+|1-epsilon^(t+1)|.
At least one member is good. The singleton and these L-1 pairs prove the claim, including L=1.

For c,d in [R,2R) and t in G,
  |c-d epsilon^t|^2
      =(c-d)^2+cd|1-epsilon^t|^2.
Therefore the corresponding ordinary distance lies in
  [delta R/2,4R).                                    (6)

The lower bound comes from c,d>=R; the upper bound comes from c+d<4R.

## 6. Sum over dyadic bands

Partition C into the finite collection of nonempty sets
  C_j=C intersect [2^j,2^(j+1)),
and put r_j=|C_j|. Thus sum_j r_j=r.

For band j, use every t in G and every unordered pair from C_j, including equal radii. There are at least
  L r_j(r_j+1)/2
labels. Section 4 bounds every squared-distance fiber by M, so their image D_j has
  |D_j|>=L r_j(r_j+1)/(2M).                           (7)

Here D_j can equally well be viewed as ordinary distances, because squaring is injective on nonnegative reals.

By (6), a fixed positive distance d belongs only to bands with
  d/4 < 2^j <= 2d/delta.
The logarithmic interval has length log_2(8/delta), so the safe integer bound
  K=1+ceil(log_2(8/delta))                            (8)
controls the number of bands containing that distance.

All D_j are subsets of the full cross-distance set. Hence
  K |Delta(A,B)| >= sum_j |D_j|
    >= [L/(2M)] sum_j r_j(r_j+1)
    >= [L/(2M)] (2r)
    =n/M.

This proves (1) with c_epsilon=1/(MK).

Infinite order and positivity of the radii give the point counts and disjointness: equality c epsilon^i=d epsilon^j first forces c=d by absolute values, then i=j by infinite order.

## 7. Consequences and exact limitations

For each fixed infinite-order algebraic unit, complete rational-shell constructions using adjacent exponent blocks cannot improve the n/sqrt(log n) scale: they already have a linear number of cross distances. The result applies even to exponentially or superexponentially separated radii and arbitrarily many shells.

An expanding real conjugate is not needed. The proof works with any expanding complex conjugate, so it is not confined to a specific mixed signature.

Both parameters M and K can deteriorate when epsilon varies with n. For example adjoining large roots can bring expanding conjugates toward the unit circle and the physical unit toward one. Such varying-unit families need a separate argument; the prime-root Galois obstruction in the companion note handles one natural example uniformly.

The proof also uses complete adjacent blocks and rational radii. Arbitrary sparse exponent sets may fail the uniform good-chord count, and allowing algebraic radii need not leave them fixed by sigma. No extension to those cases is asserted.
