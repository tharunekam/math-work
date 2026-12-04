# A conditional all-width first-offset bridge

Assume the coin characterization hypotheses and let A=B+uQ be a first
departure from the binary powers through B, with u>0 odd, 0<uQ<B, and
Q a power of two. Suppose the following corridor bounds are available.
For each row, an entire rank-at-most-h ray with dyadic step p and
dimension j=log₂(B/p) is impossible if it starts at least at B and
has at least B units of unused room before 2A.

| h | sufficient dimension j |
|---|---|
| 1,2 | the full-ray obstruction is unconditional; require j≥h for its rank-step power chain |
| 3 | j≥7 |
| 4 | j≥8 |
| 5 | j≥15 |
| 6 | j≥19 |
| h≥7 | j≥3h+1 |

Then no such first departure exists, for any bit length of u or any
ambient binary scale. In particular, proving all the assumed corridor
rows would imply the registered classification. The infinite family
of assumed corridor bounds is outstanding. This paper/computational
lemma is not a Lean proof of that family or of the root.

## Protect only one candidate

Let L be the actual bit length of u and U=2^L. The finite-state
certificate below chooses disjoint ordinary signed masks with

    P−N=u,  N<U/2≤u,  P<3U/2.

It also chooses one specified side of the comparison A+NQ=B+PQ.
With the appropriate old anchor described below, the specified candidate
is at least as long as its distinct competitor. Only the specified
side's descending prefixes need protection. If all of them were optimal,
its competitor of equal or smaller size would contradict uniqueness or
minimality. This observation is essential; insisting on simultaneous
prefix protection of both sides has genuine dead prefixes.

In particular, if the protected candidate has no residual digits, its
optimal anchor itself would give this immediate contradiction. Otherwise
one can equivalently consider its first failed augmentation. Before
appending a digit 2^e Q its existing optimum omits that digit and has
some positive cardinality h. The certificate ensures the appropriate
dimension guard for h. This includes 2^h 2^e Q≤B, so all required
dyadic powers exist and the predecessor's value is at least B.
The earlier rank-step lemma forces a rank-at-most-h ray from the
new amount. Every prefix start is at most T=A+NQ<2A−B, so the
assumed corridor excludes it.

The negative side has the single anchor A. When the top carry is zero
the positive side has anchor B. When the top carry is one and UQ=B,
use anchor 2B if it is a denomination, or the optimal two-copy anchor
{B,B} otherwise. In the latter case no one-coin payment at 2B exists.
The ordinary leading half bit is absent in the carry-one case, so every
further digit is strictly below B/2. The positive and negative full
candidates are always different because A occurs only on the negative
side.

When UQ<B a positive terminal U is a genuine smaller binary coin.
Begin by attaching UQ to B. Here 2UQ≤B supplies the dyadic chain. If B+UQ were a denomination,
the failed augmentation of the one-coin optimum {B} by UQ would
give an impossible full rank-one ray. Otherwise {B,UQ} attains the
minimum cardinality two and is unique. Treat this pair as the double anchor for the remaining
digits. In this case use the absent-2B automaton whatever the actual
global membership of 2B. Every tested physical dimension is at least
its dimension measured from U. The single-anchor carry-zero case also
persists with the larger true dimension.

## Exact high-to-low certificate

At descending depth d=L−e, let C(d) be the largest admissible prefix
cardinality from the displayed table. If the bit has positive sign, its
predecessor rank is the number of positive ordinary digits seen so far,
including this bit, plus one if the terminal positive carry requires
a double anchor. This latter unit also enters the positive candidate's
total length, relative to the common baseline of one anchor. Negative
prefix rank is just the number of negative digits seen including the
one being tested. The no-digit state of a double anchor is already
optimal; the extra expense is only carried into subsequent prefix tests.

For a given input bit b and higher boundary carry c, try each lower
boundary carry c'∈{0,1} and use the signed digit z=b+c'−2c when
z∈{−1,0,1}. The final lower carry must be zero. Telescoping gives
the exact integer identity with a positive terminal 2^L when the
initial higher carry is one. For the leading one bit allow precisely

* initial higher carry zero, z=1, next carry zero;
* initial higher carry one, z=0, next carry one.

In particular no negative 2^(L−1) occurs. This enforces the room
inequality directly. In the double-anchor case either leading option
incurs one positive unit. In the single-2B case only the first does.

A path fixes either the positive or the negative sign as its protected
side. At a prefix retain a lower bound x on C(d) minus the current
protected-side expense, and a lower bound y on current protected expense
minus the opposite expense. If q equals +1 when the next digit uses the
protected sign, −1 when it uses the other sign, and 0 when absent,
the new pair of lower bounds is

    x' = min(4, x + C(d+1)−C(d) − 1[q=1]),
    y' = min(7, y + q).

Discard paths with x'<0 or y'<−7. This conservative truncation only
rejects some otherwise valid paths. Every retained path enforces the
protected prefix guards, and if it ends with y'≥0 its true protected
candidate has length at least that of its opposite. Lower bounds can
also be replaced by any smaller admissible values; including these
in a downward closure does not add spurious accepted words.

For each input prefix the implementation computes the downward closure
of the reachable pairs separately at both carries and modes. This
four-part profile represents existential choices after the entire word
is known; no online digit choice is asserted. A larger profile can
simulate every continuation of a contained profile. At each level it
therefore suffices to retain the inclusion-minimal profiles when checking
the universal assertion for all input words. For the next input bit
one, every retained profile must have an accepting continuation ending
in lower carry zero with nonnegative score. This tests every odd final
word; even prefixes are still propagated for future input bits. Width
one is accepted by the carry-zero leading choice and positive protection.

Past depth 22 the capacity increments are periodic with period three.
With K=4 and G=7 the exact collections of inclusion-minimal profiles
repeat for the same phase. Depths here index the next digit to be read.

| Positive terminal carry uses | First identical phase layers | Largest number of minimal profiles |
|---|---:|---:|
| a double anchor | 71 and 74 | 141 |
| the single denomination 2B | 68 and 71 | 176 |

Every odd-word test in the respective preperiod and period passes. Equal
profile collections at equal phases have the same two transitions, so
induction covers all later widths. Replay the deterministic finite check
with `python onesided_guards.py --k 4 --g 7 --limit 120` in this
directory. It imports the capacity and inclusion-minimization helpers
in `guard_frontiers.py`. A full proof still requires the all-height
corridor assumed at the start.
