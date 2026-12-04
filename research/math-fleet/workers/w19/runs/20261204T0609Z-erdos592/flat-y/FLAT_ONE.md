# All uniform height-three profiles with constant second height one

## The finite theorem

For every nonempty finite word X over `{1,2,3}`, let Y consist of
`len(X)-1` copies of 1. The common profile `(X,Y)` on AB, AC, and BC has a
successful schedule in the finite synchronous common-owner event model.

This is an arbitrary-length construction. It does not assume a bounded
number of cuts. It does not provide an adaptive strategy, a simulation from
the compressed model to adaptive tree games, or an ordinal Ramsey theorem.

The implementation is `flat_one.py`. It uses the already reconstructed S
and U families where their conditions hold, and the five-phase formula below
in all remaining cases. It never searches for the target event word.

## Reduction to the remaining shape

Write `m = len(X)`, and number the X gaps from 0 to m-1. Each first owner
has m+1 cuts, each second owner m cuts, and each pair has terminal clock
`2m+1`. Let q be the first maximum-X position and r the last.

For S(q), the maximum-host condition holds by definition of q, and its Y
condition holds because all X values are positive. Thus failure of S(q)
requires an X value strictly between X[0] and max(X), before q. There are
only three allowed heights, so max(X)=3, X[0]=1, and a 2 occurs before the
first 3. Dually, failure of U(r) requires X[m-1]=1 and a 2 after the last 3.

Hence if S/U do not already provide the schedule, define:

- a: the first position of 2;
- q: the first position of 3;
- s: the last position where the suffix X[q+1:] attains its maximum.

Then `1 ≤ a < q < s ≤ m-2`. The four exact maximum identities are

| Segment | Maximum |
| --- | --- |
| X[:a] | X[0] = 1 |
| X[1:q] | X[a] = 2 |
| X[a+1:s] | X[q] = 3 |
| X[q+1:] | X[s] |

The first identity uses that a is the first 2 and q is the first 3. The
second segment includes a. The third includes q. The last is the definition
of s. Failure of U ensures a suffix 2 and the final value 1, so s is not the
last position, even when the suffix maximum is another 3.

## A's five phases

Describe A's two marked subsequences by their last leaf indices `(AB,AC)`.
Start with a common first leaf `(0,0)`, then use the following stages:

| Stage | Endpoint | Geometry |
| --- | --- | --- |
| H1 | `(a,1)` | AB's initial segment lies in AC gap 0 |
| V2 | `(a+1,q)` | AC's next segment lies in AB gap a |
| H3 | `(s,q+1)` | AB's middle segment lies in AC gap q |
| V4 | `(s+1,m)` | AC's remaining segment lies in AB gap s |
| H5 | `(m,m)` | AB finishes after C's finish handoff |

Each stage endpoint before the final tail is a shared A cut. Inside an H
stage, only AB receives the intermediate A cuts; inside a V stage, only AC
does. Give the physical A gaps the heights of the actively traversed X
segment. The four displayed maximum identities prove that every gap of both
marked subsequences is exactly its prescribed X value. Every non-host gap
is read directly from X.

## B and C make these phases turn-legal

Start A with its first AB and AC cuts shared. Run the BC prefix through
B's cut m-2 and C's cut m-2; share that last C cut with its first AC cut.
B then makes its first AB cut after a physical gap X[m-2]. This seeds B's
penultimate BC interval before B's flat AB span starts.

During H1, alternate A's AB cuts with B's AB cuts. At H1's last B cut,
also make B's penultimate BC cut. That closes the seeded interval at exactly
X[m-2], because all intervening B gaps are 1. BC now permits C.

During V2, alternate C's AC cuts and A's AC cuts. After V2's final shared A
cut, make C's next cut shared by AC and BC. This is C's final BC cut. Then
B makes its pending AB cut without advancing BC. BC now permits B, so H3
can alternate AB normally.

At H3's last B cut, also make B's final BC cut. The BC gap just closed is
X[m-1]=1, exactly the value of every B gap during this part of its flat AB
span. BC is now terminal and permits C. V4 therefore alternates AC until AC
is terminal. C can then finish and release the remaining AB suffix H5.

Every physical C gap after its first event is 1. Both C decorations have the
constant second profile. Every physical B gap after its first AB cut is 1
until BC completes, and its later AB suffix also uses gaps 1; its AB profile
is therefore constant 1. Its earlier BC prefix was read directly from X.

For additional index transparency, the three pair clocks at the principal
boundaries are:

| Boundary | AB | AC | BC |
| --- | ---: | ---: | ---: |
| After B's first AB cut | 2 | 2 | 2m-2 |
| After H1 | 2a+2 | 3 | 2m-1 |
| After V2 and the C/B return cuts | 2a+4 | 2q+2 | 2m |
| After H3 | 2s+2 | 2q+3 | 2m+1 |
| After V4 | 2s+3 | 2m+1 | 2m+1 |
| After H5 | 2m+1 | 2m+1 | 2m+1 |

In particular H5 explicitly uses the early-C finish. Removing it is not a
permitted simplification; the checked normal-form counterexamples explain
why preserving that handoff matters.

## Verification and review

The formula was independently reconstructed by `height_schedule.verify` for
all three constructor branches, the basic pyramid, the longer staircase,
multiple occurrences of height 3, and a 220-gap word. The checks validate
the event implementation; the arbitrary-length proof is the construction
and identities above. Both the root agent and the independent frontier agent
reviewed the indices, clocks, and maximum equalities without finding a defect.
No Lean kernel certification of this complete event constructor is claimed.

Strictly increasing relabeling extends the construction to any three
positive X heights with constant Y equal to their minimum. The statement
does not extend by this argument to Y strictly below three distinct X
heights: that introduces a fourth distinct prescribed height.
