# Erdos30: Fourier-positive profiles excluded by exact collision structure

Date: 2026-12-04. Research lane: upstream_cleanup, supporting w38.

**Status:** Complete ordinary proofs and finite exact verification. No Lean checking,
official OMA acceptance, proof of Erdos30, or claim of historical novelty is asserted.

## 1. Cyclic autocorrelations and a necessary matching condition

Let M be odd and A be a subset of Z/MZ. Define

    R(t) = #{(x,y) in A^2 : x-y=t}.

Assume R(t)<=2 for every nonzero t. Let m=(M-1)/2 and let
fold(t)=min(t mod M, M-(t mod M)). Write

    C={c in {1,...,m}: R(c)=2},
    H={h in {1,...,m}: R(h)=0}.

The doubled classes C admit a partition into singleton classes and pairs.
Every singleton c satisfies

    fold(2c) not in H union {c}.                         (L)

Every paired c!=d satisfies

    fold(c+d), fold(c-d) not in H union {c,d}.            (E)

Equivalently, the graph on C with loops allowed by (L) and ordinary edges
allowed by (E) must admit a matching covering every vertex. This is a
necessary condition only.

### Proof

For c in C there are exactly two ordered representations

    x-y = u-v = c.

Their four endpoints cannot have support of size two: identical pairs are
not two representations, while reversed pairs would give 2c=0, impossible
for nonzero c in an odd-order cyclic group.

If they have three endpoints, the endpoints form a three-term progression
with step c. Therefore 2c is represented. If fold(2c)=c, then 3c=0 and the
three progression edges around that cycle would give R(c)>=3. This proves
(L), and we assign c to a singleton.

If all four endpoints are distinct, set t=x-u=y-v. These are two distinct
representations of t, so R(t)=2. The class d=fold(t) belongs to C.
It differs from c: t=c forces u=y, and t=-c forces v=x. The cross differences
x-v=c+t and y-u=t-c are represented and nonzero. Neither of their folded
classes can equal c or d, since that would provide a third ordered
representation of one of these doubled classes. Thus (E) holds.

The two displayed representations of t exhaust its representations. Applying
the same construction to class d therefore recovers class c. Folding may
reverse both directed edges, which does not alter the recovered class.
Consequently this construction is an involution on the nonsingleton
classes, proving the asserted partition.

## 2. An infinite family of impossible profiles

Fix integers r>=1 and k>=4r+1. Put

    M=k(k-1)+1,    m=(M-1)/2,
    C={m-r+1,...,m},    H={1,3,...,2r-1}.

These sets are disjoint. Define the symmetric integer profile R by

    R(0)=k;
    R(t)=2 when fold(t) is in C;
    R(t)=0 when fold(t) is in H;
    R(t)=1 otherwise, for t!=0.

Then:

1. R is nonnegative, symmetric, integer valued, and sum_t R(t)=k^2.
2. Every discrete Fourier coefficient of R is nonnegative.
3. R is not the autocorrelation of any subset of Z/MZ.

The third assertion does not require an integer Sidon ordering or a span
condition: no cyclic set realizes this profile.

### Proof of the basic and Fourier conditions

There are r doubled and r missing antipodal classes, so

    sum_t R(t)=k+(M-1)=k^2.

For a nontrivial character with angle theta=2*pi*j/M, its Fourier coefficient is

    k-1 + 2*sum_{c in C} cos(c*theta)
        - 2*sum_{h in H} cos(h*theta)
      >= k-1-4r >= 0.

The trivial Fourier coefficient is k^2. Thus the circulant matrix associated
with R is positive semidefinite. If k>=4r+2, every coefficient is strictly
positive, so even positive definiteness does not ensure set realizability.

### Proof of impossibility

Write each c in C as c=m-i with 0<=i<=r-1. Then

    fold(2c)=1+2i in H.

Hence every loop permitted by condition (L) is absent.

For distinct c=m-i and d=m-j in C, the two folded classes in (E) are

    fold(c-d)=|i-j|,
    fold(c+d)=1+i+j.

Both are positive and at most 2r-1. Their parities are opposite, so one is
an odd member of H. Consequently no ordinary edge is permitted either.
Since C is nonempty, no matching can cover it. The necessary condition in
Section 1 proves impossibility.

For r=1 this already excludes C={m}, H={1} for every k>=5, although the
Fourier coefficients are all nonnegative. The Fourier-positive r=1 example
from the earlier notes had a different missing class and is not contradicted.

## 3. Quantitative consequence for ordinary Sidon rulers

Now additionally assume A={0=a_0<...<a_(k-1)=D} is an integer Sidon set,
D<M, with M=k(k-1)+1. Let q_3,q_4 count pair-sum carries with respectively
three and four distinct marks, as in carry-structure-and-variance.md.
Recall r=|C|=2*q_4+q_3.

Suppose, for an integer w with 1<=2w-1<=m, that

    C is contained in {m-w+1,...,m}.

Then A has at least q_3+q_4 distinct odd positive differences at most 2w-1.
In particular,

    |H intersect {1,3,...,2w-1}|
        <= w-q_3-q_4
         = w-(r+q_3)/2
        <= w-ceil(r/2).                               (B)

### Proof

For a three-mark carry, its two complementary cross differences are c and
M-c, with c in C. The difference of the other two marks is M-2c, which is
odd, positive, and at most 2w-1.

For a four-mark carry, order the marks as x_1<x_2<y_1<y_2 and put

    alpha=x_2-x_1, beta=y_1-x_2, gamma=y_2-y_1.

The carry equation gives M=alpha+2beta+gamma. The complementary cross
differences beta and alpha+beta+gamma show that beta is in C. Hence

    alpha+gamma=M-2beta <= 2w-1.

This sum is odd, so exactly one of the two side differences alpha,gamma
is odd. It is positive and at most 2w-1.

The odd side differences selected from different carries are distinct.
If two were equal, the integer Sidon property would identify their unordered
pairs of endpoint marks. But a fixed unordered pair can be a side of at most
one carry: its pair sum can have at most one partner at distance M, because
unordered pair sums are unique and their total range [0,2D] has width <2M.
This proves the claimed number of represented odd differences. There are
w odd integers in [1,2w-1], so subtracting the represented ones gives (B).

The consequence is quantitative but does not imply g=M-D=O(k^(1+epsilon)).
It is useful only when the doubled classes are localized sufficiently close
to M/2. It is vacuous in the perfect-difference-set case r=0, and an arbitrary
ruler may have its doubled classes spread over a much wider range.

## 4. Exact finite verification and scope

profile_verifier.py examines every subset containing 0 of odd cyclic groups
of orders 5,7,...,21, for cardinalities 2 through 6 that could satisfy
k(k-1)<=2(M-1). Of the 43989 subsets examined, 13551 have all nonzero
multiplicities at most two. All 13551 satisfy the exact involutive matching
construction and conditions (L),(E).

The script also checks the disjointness, integer total mass, analytic lower
bound k-1-4r>=0, and absence of every allowable loop and edge for all 288
profiles with 5<=k<=50 and 1<=r<=floor((k-1)/4). No floating-point Fourier
calculation is used as a proof.

The finite ranges corroborate the ordinary proof; they do not establish
the infinite-family theorem or any asymptotic assertion by enumeration.

This result exposes a concrete gap between a Fourier-positive difference
profile and an autocorrelation of a Boolean set. It does not contradict or
strengthen the previously checked cubic moment countermodel without further
work identifying which polynomial localizers enforce this matching condition.
