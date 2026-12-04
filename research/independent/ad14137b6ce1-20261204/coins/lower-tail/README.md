# Sharper inherited corridor rooms

`separated-lower-rooms.json` gives pointwise improvements at heights three
through six. All 123 selected transitions were replayed by
`verify_separated_rooms.py`; the hash-bound result is
`separated-room-replay.json`.

The exact earlier height-three cumulative rooms were recovered from the
original search and dual rows at immutable commit
`0c85459471dfc82f508c9618e60c389e7eba0c18`. Their sum at dimension seven
matches the archived rational theorem exactly. The restored rows and
`height3-exact-rooms.json` are in `../archive/resume-basis/`.

New finite gates use the independently audited wide-bin moments and the
separated-side lemma. A balanced signed representation can protect only
its longer side, with no adjacent bits on that side. Its q-th bit therefore
has dimension at least s−l+2q−2 and its prefix value is at most
(4/3)(1−4^(−q))2^(l−s)B. The exact exceptional-word counts at budgets two
through five count all ordinary signed representations; the separated-side
lemma justifies using those same counts with the stronger prefix bound.

Each selected transition either reuses a complete earlier room, reuses a
previously checked finite gate with a smaller remaining tail, or verifies
a new integer moment/dual bound. The fractional-transfer charge is
(W+2^(h−1)−2)/2^s. Lower-height exits and the protected-mask reserve are
charged through the exact maximum. At the sparse-cone endpoint the proof
uses the smaller of the archived corridor and 3/64.

For illustration, the height-six room at dimension 38 improves to about
0.43126B, at 30 to 0.70684B, and at 21 to 0.78519B. The original height-six
bound at dimension 19 remains 0.88131B. These are paper theorems with exact
finite arithmetic, not Lean root acceptance or an upstream solution.
