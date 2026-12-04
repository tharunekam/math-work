# A global counting inequality with unequal anchor probabilities

This is a hand proof. It applies to a whole range of support sizes without
partitioning by support size or giving up a color class. It is not a proof
of the Ramsey conjecture. The fixed-power obstruction is recorded below.

## The probability inequality

Let I be a maximum independent set of a finite simple C4-free graph G.
For a nonempty set B outside I, let m=|B|, e=|E(G[B])|, and let S(b)
be the neighbors of b in I. Assign each i in I a number 0<t_i≤1. Put
h_b=∏_{i∈S(b)} t_i. For any common lower bound 0<r≤min_{b∈B} h_b,

    m r/2 + m r²/2 − e r² ≤ ∑_{i∈I} t_i.                   (1)

Independently sample anchors i with probabilities t_i, forming T⊆I.
Keep a vertex b of B if every anchor in S(b) was sampled and an independent
coin of probability r/h_b succeeds. Use separate coins for distinct b,
independent of all anchor choices. The resulting set X has marginal r at
every vertex. If bb' is an edge whose endpoints share no anchor, its
retention probability is r². If they share i, its probability is r²/t_i:
the anchor i is sampled only once for both endpoints. There is at most one
shared anchor by C4-freeness.

There is a second use of C4-freeness. Fix b and i∈S(b). At most one
neighbor b' of b lies in N(i), since b and i have at most one common
neighbor. Thus the excess of the expected induced edge count over e r² is
at most

    (r²/2) ∑_{b∈B} ∑_{i∈S(b)} (1/t_i−1)
      ≤ (r²/2) ∑_{b∈B} (1/h_b−1)
      ≤ m(r−r²)/2.

The factor 1/2 counts each undirected edge once. The middle inequality is
the expansion of ∏(1+(1/t_i−1)) into nonnegative terms. This avoids a loss
depending on the number of different support sizes. In a triangle-free
graph there is no shared-anchor edge at all and this excess is zero.

For each outcome one may delete one endpoint of each surviving edge,
obtaining an independent set of size at least |X|−|E(G[X])|. Every
remaining vertex avoids I∖T. The cardinality maximum of I consequently
gives |X|−|E(G[X])|≤|T|, even if the left-hand side is negative. Taking
expectations proves (1). This is where global maximum cardinality enters.

## One inequality for the entire range of zero-support sizes

Use the elementary C4-free edge bound e≤m^(3/2) (also in the verified
research packet). At r=1/(4√m), (1) gives

    √m/16 + 1/32 ≤ ∑_i t_i                                  (2)

whenever h_b≥r throughout B. Split I=J∪Z, with j=|J| and z=|Z|; these
sets need not be its positive and zero roots to apply the inequality.
If each b in B has at most D neighbors in Z, for an integer D≥1, set
t_i=1 on J and t_i=r^(1/D) on Z. Then

    √m/16 ≤ j+z(4√m)^(−1/D).

If √m≤32j use m≤(32j)². Otherwise the term with z is at least √m/32,
which gives m≤(32z)^(2D/(D+1)) after dropping the improving factor
4^(−2/(D+1)). Hence

    |B| ≤ max{(32j)², (32z)^(2D/(D+1))}.                    (3)

No assumption on the number of neighbors in J and no factor D+1 or
summation over all d≤D is present. Empty B is trivial. For D=0 set all
probabilities on J to one and let the probabilities on Z decrease to
zero in (2); in particular m≤(16j)².

## Combining thinning with private representatives

Suppose J consists of the positive roots and p_v is a private representative
for each v∈J. Let H be their induced graph, indexed by J. Assume B is
disjoint from the representatives, as holds for mixed outside vertices.
For each v put A_v={b∈B∩N(p_v): v∈S(b)}, D_v=(B∩N(p_v))∖A_v, and

    w_v = max(0, t_v − r (|A_v| + t_v |D_v|)).

The right side of (1) can be decreased by

    max_{L independent in H} ∑_{v∈L} w_v.                    (6)

Indeed, fix any independent L before sampling. For every outcome reinsert
all p_v for v∈L∩T for which p_v has no neighbor in X. They are disjoint
from X and I, independent of each other, and avoid the untouched roots
I∖T since p_v's only old neighbor was v. They stay independent of X after
the endpoint deletions. The probability that b∈X and v∈T is r if v∈S(b),
and r t_v otherwise, since in the second case the retention of b is
independent of sampling v. A union bound over all b∈B∩N(p_v) shows that
the probability of reinserting p_v is at least w_v. Sum expectations,
then optimize L; no independence of the reinsertion events is needed.

Common-neighbor uniqueness gives |A_v|≤1. For a family B avoiding the
representative of every positive root it meets, A_v is empty for every v.
Moreover, the zero traces of distinct neighbors of p_v in B are pairwise
disjoint: otherwise p_v and the repeated zero root would have two common
neighbors. If each b∈B has at least d≥1 zero neighbors, this gives
d (|A_v|+|D_v|)≤z. In the far case w_v≥t_v max(0,1−rz/d).
Thus the gain in (6) is explicit in terms of the full representative graph,
but may be small when its independent sets are small or many neighbors
of representatives survive. It supplies no unconditional power saving.

## A necessary support profile in the actual hard family

For any positive integer M, and any probabilities with ∑t_i<√M/16,
there are fewer than M outside vertices b with

    ∑_{i∈S(b)} log(1/t_i) ≤ log(4√M).                         (4)

Otherwise choose exactly M of them. Condition (4) gives h_b≥1/(4√M)
throughout that set, contradicting (2). Thus this is a constraint on
the original outside vertices, not just an averaged inequality for
a family picked after the sample.

For example suppose the H0–H2 hypotheses in expansion-exchanges.md hold.
Let M=floor((C/8)j a^(p−1)), and suppose M≥1. There are more than 2M
mixed vertices in the stated moderate total-support range. Take the common
probability min(1,√M/(64j)) on J and min(1,√M/(64z)) on Z, omitting the
value on an empty part. Their total is at most √M/32. More than M of the
moderate vertices then have counts x=|S(b)∩J| and y=|S(b)∩Z| satisfying

    x log(max(1,64j/√M)) + y log(max(1,64z/√M)) > log(4√M). (5)

Here the hard mixed family forces j,z>0. Bounds (4) and (5) express a
lower support constraint that can be combined with the earlier upper
cutoff on the very same vertices. They do not contradict that upper
cutoff: when D grows the exponent in (3) tends to two, and logarithmically
growing supports, for example, are not excluded by a constant lower
threshold. Any use of these estimates to prove a fixed Ramsey power saving
must overcome this remaining gap.


## Verification scope

The independent derivation is in `heterogeneous_thinning_review.md`. The
triangle example there attains the excess m(r−r²)/2, so that universal
allowance cannot be reduced. The checker enumerated 3,462 exact
two-stage probability laws (22,756 positive-probability outcomes),
including 266 shared-root edge marginals. The root worker repeated the
checker and obtained byte-identical stdout and empty stderr; see
`heterogeneous_thinning_receipt.json`. The representative bonus was
independently checked by hand: reinsertion is valid on each outcome,
and the joint root/retained-vertex probability in its union bound is r
or t_v r depending on actual membership in S(b). That bonus is not
among the enumerated finite probability tests or the 122 Lean declarations.
