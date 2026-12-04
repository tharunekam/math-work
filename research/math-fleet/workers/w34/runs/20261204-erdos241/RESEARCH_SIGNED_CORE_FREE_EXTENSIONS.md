# Finite signed-core extensions of a B3 set

Status: written elementary proof, not Lean-checked. This is a scope limitation
for arguments based on finitely many local patterns. It gives no sequence at
positive cubic density, no improvement to the interval upper constant, and no
upstream resolution of Erdos241.erdos_241.

## 1. Statement and exact protected targets

Write S(A)=A+A-A. A B3 set has distinct sums of three-element multisets;
repetitions are allowed. Suppose that A is a finite integer B3 set and T,U
are finite sets of integers such that T is disjoint from S(A), while U is
disjoint from both S(A) and T. There is a finite integer B3 extension A' of A
with exactly |A|+3|T| elements, containing three distinct dedicated labels
p_x,q_x,r_x for each x in T, all new and pairwise distinct across targets,
such that p_x+q_x-r_x=x. Every y in U remains outside S(A'). Each x in T is
outside A' and has exactly the two ordered representations obtained by
swapping p_x and q_x. Old representations persist; an old member a acquires
the unavoidable degenerate representations a+b-b for new b. Thus a demand
for *unchanged fiber counts at old members* would not be valid.

Write n=|A|+3|T|, v=|U|+|T|, and put

  K = 3 n + 3 binom(n+1,2) binom(n+2,3) + 9 v n^2.

If T is nonempty and A,T are in [1,N] with floor(N/2)>K, the entire extension
can be taken in that same integer interval, with A kept in place. U may be
anywhere. Otherwise, for X=max(0,max_{x in T}|x|), all new labels may be taken
positive and at most 3X+2(K+1), irrespective of the sizes of the old labels
and the protected targets. The empty target set requires no construction.

## 2. Free extension at one hole

Work in the free abelian extension of the base integer group by two generators
P,Q. At an uncovered target x adjoin P,Q,R=P+Q-x. The labels are distinct
formally and are different from old labels. After any common summands have
been canceled from a putative equality of three-multiset sums, vanishing of
the P,Q coordinates forces the net multiplicity vector of P,Q,R to be
(k,k,-k). More than one unit of |k| uses at least four slots on one side.
If k=0 all new symbols cancel. A collision of two equally sized multisets of
old labels of size at most three is impossible: pad to size three using any
one old element if required (if there are no old labels, both sides are
empty). If k=1, the only oriented new terms are P+Q on the positive side and
R on the negative side. Before cancellation of any old terms at most one old
positive and two old negatives are available. In the exactly-three sums,
one can either keep original shared new labels or pad the residual counts:
any shared new label would give at least three new positives and two new
negatives, leaving zero old positives and one old negative, forcing x itself
to be an old label, already excluded. With no shared new label the relation
is x+a=b+c for old a,b,c. If a cancellation leaves just x=b for an old b,
this too is excluded since A is contained in S(A). The k=-1 case reverses
the equality. Thus no distinct formal three-multisets have the same sum.

For a target y outside S(A) and different from x, a candidate signed
representation has two positive slots and one negative slot. If its formal
P,Q coefficient vanishes, either all new symbols cancel, leaving a signed
old representation (or a single old label); or its multiplicity vector is
(1,1,-1) and its value is exactly x. The reverse vector cannot fit the
negative side. So none of the protected-target equations is identically
true. Conversely x cannot be a new member in a successful B3 specialization:
a proper signed representation p+q-r equal to y in A' would imply equality
of the two pair multisets {p,q}={r,y} by B2, contrary to distinctness.
Two ordered representations at an outside value must have the same negative
entry and unordered positive pair: compare p+q+r' and p'+q'+r by B3; since
r is unequal to p,q, it must equal r'. This also proves the stated uniqueness.

One may alternatively adjoin all blocks with independent formal variables
at once. In a formal three-vs-three collision there are at most two active
blocks, because each nonzero block consumes at least three slots. If two
are active they have opposite signs and fill all six slots, forcing their
targets equal. This cannot happen at distinct targets. The sequential
argument below gives a smaller quantitative count of specialization tests.

## 3. Quantitative specialization without moving old labels

Process the targets one at a time and add the still-unprocessed ones to U for
that step, to ensure they remain available. At a step the total number of
labels after adjoining P,Q,R is at most n, and the number of targets protected
on the step is at most v. Avoid the following equalities in the two ordinary
integer variables P,Q after replacing R by P+Q-x:

* coinciding labels with at least one new label: at most 3n equations;
* coinciding sums of two different size-three multisets, one involving a
  new label: the number of possible multisets involving a new label is at
  most 3 binom(n+1,2), and the number of mates is at most binom(n+2,3);
* a protected y equaling a signed triple with some new label: there are at
  most three positions times three new labels times n^2 choices per y.

Every listed forbidden equation is a nonzero affine polynomial, by the
formal proof (a nonzero constant is allowed). On a product of two sets of L
distinct integers, such a polynomial has at most L zeros: solve for a
variable with nonzero coefficient, or note there are no zeros for a nonzero
constant. With L=K+1, the union of the forbidden sets has size strictly less
than L^2. Exhaustive search of this finite rectangle therefore finds a good
choice. This is an existence algorithm with no primality or randomness
assumptions. Already true old-old equalities of identical multisets were not
counted as forbidden equations.

For x in [1,N], the integer interval [(x+1)/2,(x+N)/2] contains at least
floor(N/2) integers and is contained in [1,N]. Take any L of them for each
of P,Q. Then R=P+Q-x also lies in [1,N]. Without an initial window, choose
P,Q in [X+1,X+L]. All three new labels are positive and R is at most
3X+2L. The same boxes work at every step: previous labels need not lie below
their left endpoint, since the collision tests explicitly avoid them.

For rational old labels and targets in [0,1], the argument works after a
common dilation clearing all denominators (then increase the dilation if
needed). More locally, each new triple may have any prescribed nonempty
open box of feasible first two coordinates for which the resulting third
coordinate is also in its prescribed interval. A sufficiently fine common
rational grid gives more than K permissible values in each coordinate.
If an x is an endpoint, choose a feasible interior triple first; e.g. take
P,Q near (2x+1)/4, so that R is near 1/2. Dilation moves the old labels and
targets together and does not constitute preservation in the original
integer window.

## 4. Scope and the scale gap

Some cubic span is necessary even in this model with n distinct dedicated
labels. For a nonempty n-element integer B3 set of diameter D, S(A') lies in
an interval of 3D+1 integer sites. The proper negative choice c and the
unordered positive pair with repetition from A' minus {c} give
n binom(n,2) distinct outside values, by the same uniqueness argument.
Together with the n old-member values this gives

    3D+1 >= n binom(n,2)+n.

Our constructive sufficient window has order n^5+v n^2. It is therefore
not a counterexample at the conjectural cubic span. In particular one
cannot choose T to consist of a positive proportion of N integer sites and
claim this size estimate allows a cube-root number of labels: the construction
uses three new labels per target. It shows that merely requiring any fixed
collection of new proper signed fibers, with a finite protected list and no
global density requirement, cannot by itself give a forbidden configuration.

As a separate sparse consequence, enumerating all integers and applying the
one-hole step whenever the next integer is uncovered gives a B3 subset of the
positive integers whose signed sumset is all of Z. Each finite-stage property
persists to the increasing union. No density or finite-window coverage rate
at cubic scale is asserted; no novelty claim is made for this construction.
