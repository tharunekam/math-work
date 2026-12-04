# A half-rate barrier for alternating shuffles of sublinear blocks

## Status and purpose

This is an ordinary counting proof for a structural class suggested by root.
It is not a proof of Erdős 86 and makes no novelty claim. The bound applies
even when different blocks have completely different nonlinear rules. It
does not assume that the coordinates within a block are interchangeable.
The number of blocks can grow linearly with the cube dimension, so this
class is not covered by the earlier hypothesis of sublinearly many
coordinate-count classes.

The argument does not use square-freeness. When applied to square-free
graphs in the class, it excludes a maximum-antipodal-geodesic exponential
rate strictly greater than one half. No implication from the scalar
square-defect condition D=0 to a general max-pair half-rate bound is made.

## Abstract model

Partition N distinct coordinates into nonempty blocks B_1,...,B_q, each
of size at most s. For each coordinate i in block B, prescribe an arbitrary
sign function

    a_i : subsets of (B minus {i}) -> {+1,-1}.

For a permutation pi of all N coordinates, the sign at its t-th step is
a_{pi_t}(the set of earlier coordinates from pi_t's own block). Call pi
successful if these signs alternate +1,-1,+1,-1,... . Starting with -1
instead gives the same bounds.

There is no assumption on relations between the sign functions, no
identical-block assumption, and no probabilistic assumption on their values.
Only dependence on the current block state is required. Let A_N be the
fraction of successful permutations, and let

    K_s = (2^s-1)*binom(s,2),
    H_m = sum_{j=1}^m 1/j,     H_0=0.

For any integer 1<=L<=N, partition the N positions into consecutive
windows of length L, with a possibly shorter last window. Write their
lengths as ell_1,...,ell_J, where J=ceil(N/L). Then

    A_N <= exp(K_s*(L-1)*H_(N-1))
            / product_j binom(ell_j,floor(ell_j/2))        (1)

and consequently

    A_N <= 2^(-N) (L+1)^ceil(N/L)
                    exp(K_s*(L-1)*H_(N-1)).               (2)

For N=0 the empty permutation has survival one and is treated separately.

In particular, for any fixed s, taking L=max(1,floor(sqrt(N))) gives

    A_N <= 2^(-N) exp(O_s(sqrt(N)*log(N+1))),
    limsup_(N->infinity) A_N^(1/N) <= 1/2.                (3)

The estimates are uniform over all block partitions of maximum size s and
over all sign functions. The sharper truncated estimate below proves the
same half-rate conclusion whenever the maximum block size satisfies
s_N=o(N), even for nonidentical nonlinear rules.

## Step 1: condition on the window of each coordinate

Choose a uniform random coordinate permutation and reveal only the window
containing each coordinate. Conditional on this allocation, the orders
inside the windows are mutually independent uniform permutations.

Mark a coordinate as ambiguous if some other coordinate of its own block
lies in the same window. Let R_j be the number of marked coordinates in
window j, and R=sum_j R_j.

For every unmarked coordinate, its intrinsic sign is fixed by the window
allocation: its earlier same-block coordinates are exactly those assigned
to earlier windows. Their internal orders have no effect because a_i
depends on their set. This remains true even when some of those earlier
windows contain a collision within the same block.

In a window of length ell, let p be the number of positions prescribed
positive by the alternating target pattern. Thus p is either floor(ell/2)
or ceil(ell/2), regardless of where the window starts. Assign arbitrary
signs to its R_j ambiguous coordinates. For any one assignment of all
coordinate signs, the fraction of window permutations matching the target
is zero unless exactly p coordinate signs are positive. If their number
is p, the fraction is

    p! (ell-p)! / ell! = 1/binom(ell,p).

A union bound over the at most 2^R_j assignments gives an upper bound
2^R_j/binom(ell,p). Actual successful orders form a subset of this union;
the signs of marked coordinates are not assumed freely selectable.
Conditional independence of the window orders therefore gives

    P(success | window allocation)
        <= 2^R / product_j binom(ell_j,floor(ell_j/2)).     (4)

Equivalently one can take one union bound over all 2^R global assignments
and use independence only for each fixed assignment. This makes explicit
that no dependence of marked signs on previous windows is being ignored.

## Step 2: sharper moments by exposing one coordinate at a time

Root supplied the following improvement of the original blockwise
exposure argument. Expose positions of individual coordinates, in a fixed
order grouping each block contiguously. Let R_partial count ambiguous
coordinates among those already placed. If the next coordinate enters a
window containing zero, one, or at least two earlier coordinates of its
own block, the increase in R_partial is respectively 0, 2, or 1.

Suppose T>=1 positions remain available, and this coordinate has r earlier
blockmates. Given all previous placements its position is uniform among
those T positions. A union bound over its r earlier blockmates gives

    P(a same-block window collision | past)<=r(L-1)/T.

Therefore the conditional multiplier of 2^R_partial satisfies

    E[2^(increase in R_partial) | past]
        <=1+3r(L-1)/T.                                   (7)

Here r<=s-1, T is never zero, and an initial coordinate of a block has
r=0. If exposure stops with M positions remaining, where 0<=M<N, every
subsequent coordinate increases R_partial by at most two. Thus the final
R is at most R_partial+2M pointwise. Iterated conditioning proves

    E[2^R]
      <=4^M product_{placements made before stopping}
                    (1+3r(L-1)/T).                        (8)

For M=0 this is the full-exposure rational product with no tail cost.
For 1<=M<N, bounding r<=s-1, using 1+x<=exp(x), and summing the
deterministic denominators T=N,N-1,...,M+1 gives

    E[2^R]
      <=4^M exp(3(s-1)(L-1)(H_N-H_M))
      <=4^M (N/M)^[3(s-1)(L-1)].                          (9)

The final step uses sum_{T=M+1}^N 1/T<=log(N/M). Full exposure similarly
gives E[2^R]<=exp(3(s-1)(L-1)H_N). These estimates retain the exact
without-replacement conditional distributions. No independence between
blocks' placements is assumed.

Combining (4), (9), and the central binomial bound gives the finite theorem:
for every 1<=L<=N and 1<=M<N,

    A_N <= 2^(-N)(L+1)^ceil(N/L)
                    4^M (N/M)^[3(s-1)(L-1)].             (10)

One may replace the last two factors by the sharper rational product (8),
and replace the initial window estimate by the exact inverse product of
central binomial coefficients from (4).

## Original blockwise moment proof, retained as a cross-check

Expose the actual positions occupied by complete blocks, in any fixed
order. Before a block of size b is placed, suppose R' positions remain.
Conditional on previous blocks, its b positions are a uniform b-subset
of these remaining positions.

For any pair of coordinates in the block, after the first position is
chosen, at most L-1 of the other R'-1 positions are in its window. Thus

    P(this block has any same-window collision | past)
        <= binom(b,2)*(L-1)/(R'-1),                        (11)

when b>=2. When b=1 there is no collision, including the possible R'=1
endpoint, so no division by zero is used.

Let R_B be the number of ambiguous coordinates in this block. If there
is no collision it is zero, and otherwise it is at most b. Consequently

    E[2^R_B | past]
        <= 1 + (2^b-1)*binom(b,2)*(L-1)/(R'-1)
        <= exp(K_s*(L-1)/(R'-1)).                          (12)

The first inequality is valid even if its union-bound expression exceeds
one. The numbers R' are deterministic from the chosen block-size order
and strictly decrease between successive blocks. Iterated conditional
expectation, applied to the product of the nonnegative factors 2^R_B,
therefore gives

    E[2^R]
      <= product_{blocks with b>=2}
             (1+(2^b-1)*binom(b,2)*(L-1)/(R'-1))           (13)
      <= exp(K_s*(L-1)*H_(N-1)).                          (14)

For the last step, the positive denominators R'-1 form a subset of
1,...,N-1. No independence between different blocks' window allocations
is asserted or needed. The more precise rational product (13) is also a
valid finite bound in place of the exponential in (1).

Averaging (4) and applying (14) proves (1). The largest binomial coefficient
in row ell is at least 2^ell/(ell+1); it occurs at floor(ell/2).
Multiplying this elementary inequality gives (2).

## Half-rate theorem for every sublinear maximum block size

Suppose s=s_N=o(N). For all sufficiently large N, set

    L=floor(sqrt(N/s)),     M=sL,     alpha=M/N.

Then L tends to infinity, 1<=M<N, and
0<alpha<=sqrt(s/N) tends to zero. From (10), the logarithm of the
multiplicative overhead relative to 2^(-N), divided by N, is at most

    (1/L+1/N)*log(L+1)
      + alpha*log(4) + 3*alpha*log(1/alpha).               (15)

Every displayed term tends to zero. It follows that, uniformly over all
block-local sign rules with maximum block size o(N),

    limsup_(N->infinity) A_N^(1/N)<=1/2.                  (16)

The stopping argument is necessary to obtain this full sublinear range
from the present bounds: using H_N all the way to the final coordinate
would retain an avoidable log(N) loss when block size grows.

## Application to parity-coupled cube blocks

For an increasing edge adding i in block B to a set S, suppose its retained
sign is

    sigma_i(S) = (-1)^|S outside B| * tau_i(S intersect B),

where retained means sigma_i(S)=+1 and tau_i is any intrinsic block sign
function. Define

    a_i(U)=(-1)^|U| * tau_i(U).

Then

    sigma_i(S)=(-1)^|S| * a_i(S intersect B).

Thus a path is retained exactly when its intrinsic signs follow the global
alternating pattern. Its geodesic count divided by N! is A_N, so (1)-(3)
apply, and (16) covers every sublinear maximum block size. No claim is
made that all such arbitrary block rules produce a
square-free graph; the bound simply remains valid whenever they do.

In particular, consider the linear-parity family

    sigma_i(S)=(-1)^(c_i + sum_{j in S} b_ij),

with all interblock coefficient pairs bidirected: b_ij=b_ji=1 whenever
i,j belong to different blocks. All within-block coefficients and c_i
may be arbitrary. It has precisely the displayed parity-coupled form,
and hence satisfies the half-rate barrier for blocks of maximum size o(N).
If additionally each within-block unordered coefficient pair has at least
one entry 1, every cube square has one or three retained edges, or exactly
two adjacent retained edges; the whole graph is square-free.

For a different antipodal starting vertex x, use the set S of coordinates
already flipped away from x. The parity of the outside-block configuration
equals a fixed block-dependent sign times (-1)^|S outside B|. The local
configuration in B is x restricted to B with S intersect B flipped, which
can be absorbed into a new arbitrary intrinsic function. The same argument
is therefore uniform over all antipodal pairs. It bounds the maximum pair
count, not merely the average count over roots.

## Limits and comparison

The edge-density question for this class is elementary. Whenever the
largest block has size less than N, each direction i has a coordinate
outside its block; toggling that coordinate reverses sigma_i. Exactly half
the edges in every direction are therefore retained, so total density is
exactly one half. This observation does not bound a chosen antipodal path
count. The result proved above is the stronger uniform max-pair geodesic
bound; these models are not being presented as unresolved density
constructions.

The proof resolves this particular proposed construction mechanism even
though its graphs can have a quadratic number of even faces incident to a
vertex. It uses the decomposition of the intrinsic sign dependence into
small disjoint blocks. Arbitrary cube subgraphs have no such decomposition,
and no approximation or reduction to this class has been established.

The exponential-moment step is essential. A bound only on E[R] would not
justify replacing E[2^R] by a subexponential quantity. Likewise, independently
assigning random position parities to coordinates would not be a valid
model of a uniform permutation; the window argument keeps the exact
without-replacement distribution and the fixed global parity pattern.

`check_block_shuffle.py` supplies independent exact finite checks of the
window-conditioning count, the rational products (8), (13), and the correspondence
between the parity-coupled edge rule and alternating intrinsic signs.
The general counting argument and its asymptotic consequence have not been
formalized in Lean.
