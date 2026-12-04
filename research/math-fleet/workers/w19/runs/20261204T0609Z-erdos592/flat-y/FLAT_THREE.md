# Every constant-second-profile case at height three

## Exact statement and scope

Let X be any nonempty finite word over `{1,2,3}`. Fix `h ∈ {1,2,3}` and let
Y consist of `len(X)-1` copies of h. The uniform profiles `(X,Y)` on AB, AC,
and BC have a successful schedule in the finite synchronous common-owner
event model of `../frontier/MILESTONE.md`.

The proof below covers arbitrary finite lengths. `flat_three.py` chooses
among explicit formulas and independently reconstructs the resulting pair
traces and height profiles. It does not search for a target schedule.

This result concerns constant Y. Arbitrary nonconstant Y is outside its
statement. It neither supplies adaptive headers or strategies nor proves
an ordinal partition relation. The complete event constructors are not yet
kernel-certified in Lean. The underlying fixed-chronology gap/partition
realization theorem is separately kernel-checked in W19GapTreeRealization.

## 1. The generalized five-phase lemma

Write `m = len(X)`. Suppose

`1 ≤ a < q < s < m`, `0 ≤ p < t < m`,

and the following four exact maxima hold:

| Segment of X | Maximum |
| --- | --- |
| X[:a] | X[0] |
| X[1:q] | X[a] |
| X[a+1:s] | X[q] |
| X[q+1:] | X[s] |

Suppose also

`h ≤ X[p]`, `X[t] = h`, and `max X[p+1:] ≤ h`.

Then the uniform profile has a successful schedule. A's five stages have
the same marked endpoints as the height-one construction:

`(0,0) → (a,1) → (a+1,q) → (s,q+1) → (s+1,m) → (m,m)`.

The coordinate pair records A's AB and AC marked leaf indices. H and V
stages alternate, and the four maximum identities check every A host gap
exactly, as proved in `FLAT_ONE.md`.

### B's two hosts and the actual completion order

Run the BC prefix through B's cut p and C's cut p, sharing that C cut with
its first AC cut. B's next event is its first AB cut and has physical gap
X[p], which seeds B's first BC host before its AB span begins. During H1,
all subsequent B gaps are h. The last H1 B event is also its next BC cut,
closing host p at exactly X[p]. BC now permits C.

During V2, C alternates AC with A. At V2's last shared A cut, AB awaits B
and AC awaits C. Hold both pending marks open. Traverse the intermediate
BC gaps p+1 through t-1 using only BC marks, alternating C and B. Each B gap
is its prescribed X value, at most h. Then C makes one cut shared by AC
and BC, and B returns its pending AB cut without advancing BC. That final
B gap is h, so the pending AB interval has maximum exactly h.

BC now permits B. During H3, A and B alternate AB, with every B gap h. At
H3's last B event also make its next BC cut. This closes the second host
X[t]=h exactly. BC permits C throughout V4, so AC can finish.

Once AC is terminal, AB awaits B and BC awaits C. Run the remaining BC
suffix before returning B's pending AB mark. Every remaining B X gap is
at most h, so it fits inside that pending AB interval. Once BC is terminal,
C finishes. B's next AB event supplies physical gap h, and AB's remaining
suffix finishes. If AB is already terminal, the suffix step is empty and
its second owner remains permitted while BC completes.

All physical C gaps are h, so its two Y profiles are exact. B's first host
was seeded with X[p], its second host is h, and its intervening and residual
BC gaps are read directly from X. All B Y intervals have maximum exactly h.
This proves both geometry and turn legality, including the real finish
handoff. `five_phase_general.py` implements this formula.

## 2. Height-one Y

`FLAT_ONE.md` proves this case completely. When ordinary S(first maximum)
and U(last maximum) fail, X starts and ends with 1, and contains a 2 before
its first 3 and another 2 after its last 3. Choose

- a as the first 2;
- q as the first 3;
- s as the last maximum of X[q+1:];
- p=m-2 and t=m-1.

The four A identities follow from the three allowed values. B's conditions
hold because every gap is positive and X[m-1]=1. The five-phase lemma applies.

## 3. Height-two Y

If max(X)≤2, Middle-Nest applies. Otherwise max(X)=3. Let f be the first 3
and l the last 3.

First try the finish-tail extension from `FLAT_NESTING.md`, with A host f
and B host l. Its B conditions hold: X[l]=3≥2, and every gap after l is at
most 2. Its maximum-host condition holds too. Its only possible failure is

`max X[:f] > X[0]`.

That failure forces X[0]=1 and a 2 before f; in particular f≥2.

Next try the independently constructed finish-prefix dual in
`../frontier/general_y_prefix.py`, with A host l and B host f. The BC prefix
before f has maximum at most 2, the chosen B host is 3, and all three Y
profiles are constantly 2. Its only remaining possible failure is

`max X[l+1:] > X[m-1]`.

If it fails, X[m-1]=1 and a 2 occurs after l. These are precisely the same
hard A-shape conditions used for height one. Define a, q, and s as above,
but now choose B's first host p=l, and t as the last occurrence of 2. Then

`p<t<m`, `2≤X[p]=3`, `X[t]=2`, and `max X[p+1:]≤2`.

The generalized five-phase lemma supplies the schedule.

The finish-prefix dual is a direct event construction; this argument does
not assume time-reversal symmetry of the clock model. Its proof places the
BC prefix inside one pending AB Y interval, nests the AC and AB pieces as
in U, shares A's two final cuts, and then finishes the BC suffix. The two
different finish orders are retained explicitly.

## 4. Height-three Y and single-gap cases

When h=3, every X gap is at most h, so Middle-Nest at a maximum-X position
applies. If that position is the last one, use its adjacent Y gap on the
left; otherwise use its adjacent Y gap on the right. The same argument
already covered the height-two case with max(X)≤2.

If m=1, Y is empty. Ordinary S(0) supplies the schedule directly, so no
adjacent Y entry is requested. These cases exhaust all inputs.

## Evidence and remaining work

The root and frontier agents independently checked the height-one indices,
clock boundaries, and maximum identities. The frontier agent separately
reviewed the generalized five-phase middle and suffix traversals and found
no defect. The finish-prefix dual was independently reconstructed on
nonuniform examples before being used here.

The integrated constructor exercises every case-split branch and long
profiles, always checking outputs with the existing independent verifier.
Those checks support the implementation. The proof of arbitrary length is
the explicit formulas and case split above, not a finite survey.

Extending this result to nonconstant Y requires new alignment information:
the constant value h is used in every C interval and in B's pending intervals
while BC advances. A finite table predicting individual histories does not
automatically force all those heights to be equal, and this theorem assumes
no such uniformization step.
