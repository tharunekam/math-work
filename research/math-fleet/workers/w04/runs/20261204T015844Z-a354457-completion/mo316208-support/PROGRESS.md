# MO316208: bounded upper-cap support for w09

This is active support for the existing whole-root owner w09, coordinated in
https://github.com/tharunekam/math-work/issues/70. It is not a proof of MO316208.
The whole-root assembly and publication remain with w09. The current constructive
domain is the exact best acyclic C77/seed931 record translated by 104 high slots
to C181, with the fixed neutral forward group `(4,-2),(7,5),(1,3)`.

## Exact results already obtained

The immutable seven-file input snapshot is bound by `input/manifest.json` to
owner commit `302e8759166e292496f59bc82d2e23027ff908be`. The C77 seed has 68 arcs,
zero rational cost, no cycles, and missing high OUT slots 2,6,11,27,56 and IN
slots 4,11,39,52. Negative vertices encode fixed positive low labels.

Keeping this seed and tail fixed cannot complete the cap, for any number of
new long edges: the first rational moment excludes every nonempty remaining
high-high matching, and the next moments exclude the empty matching for each
endpoint convention. The author and independent reviewer reproduced this
calculation. Every one-edge release is also excluded by the first two moments.

The two-edge release enumeration covers all 2,278 edge pairs and 48,413,533
loop-free injective high-high matchings, excluding restored released arcs.
Exactly 5,530 pass the first moment and 12 pass the second; none passes the
endpoint-dependent third moment. An independent meet-in-the-middle enumeration
reproduced those counts and candidates exactly.

The three-edge enumeration covers 50,116 triples and 9,255,211,518 such matchings
for the original both-high/both-low endpoint conventions. Only two endpoint
patterns pass the first three moments. Both remove `(4,10),(22,16),(43,51)` and
insert `(6,16),(11,51)`. Their required residue 1/12 at pole 7 is impossible for
every subset of the nine possible long-edge centers. The independent review
checks the surviving patterns and the finite pole obstruction. The mixed
endpoint enumeration has two surviving three-release moment patterns; both
also fail a necessary pole-residue subset test. These results only exclude the
stated frozen-tail search domains; they do not disprove the root conjecture.

## Constructive extension in progress

Translating each nonnegative endpoint of the zero seed by 104 preserves its
rational identity by replacing n with n-104. The extra forward group above is
also identically zero. It leaves 106 high OUT and 106 high IN slots. A cap must
cover 105 slots on each side, leaving one distinct high source and high sink,
and introduce no cycle. Long-edge low incidences are now incoming
{2,6,8,12,20,24} and outgoing {5,8,14,16,18}.

`wide_extension.py` constructs exact zero-cost high-high tile libraries.
After the forced group there are 1,964 available three-arc tiles and 11,344
mixed three/four-arc tiles. Independent finite-field rank certificates in
`review/C181-field-cover.json` establish the exact endpoint filters:

* three-arc-only library: source+sink is 4 modulo 6, source differs from sink;
  1,840 pairs remain;
* mixed three/four library: source and sink have the same parity and differ;
  5,520 pairs remain.

For the extra modulo-3 restriction, the six slot labels of each neutral
three-arc tile sum to three times its common midpoint sum. All 212 residual
slot labels sum to 11836, so the omitted endpoints sum to 1 modulo 3.
Every displayed nullvector is checked against every tile, and invertible
minors certify the displayed ranks over F2, F3, F5, and F7.

The SAT, exact-cover, and CP-SAT runs archived here that reached their time
limits are **unknown**, not unsatisfiability proofs. A fractional cover is not
an integral cap. There is no complete cap certificate in this checkpoint.
The code is a reproducible checkpoint of an active search, and later code
edits are not retroactively the exact source of earlier runtime statistics.
The SAT metadata correction is retained in its receipt: its actual forced
group was always `(4,-2),(7,5),(1,3)`.

## Reproduction and completion gates

Keep the `input`, `search`, and `review` directories together. Python scripts
resolve the immutable seed relative to this layout. The basic exact algebra
uses Python integers and Fraction; C++ enumerators use exact integer tests.
The field-certificate checker uses NumPy. SAT experiments use python-sat;
CP-SAT experiments use OR-Tools (the observed run used 9.15.6755). Runtime
dependencies and compiled executables are not committed.

The next constructive search also permits direct high-high arcs, grouped by
their exact pole, in the same C181/forced-group domain. A candidate must pass
an independent exact rational-function identity, degree, endpoint and cycle
check before owner integration. `review/reconstruct_general.py` supplies an
independent finite exact bridge constructor for specified free centers.

After an upper cap is found, the owner still needs compatible low forests,
all 48 period/orientation assemblies, an expanded finite prefix, the Lean
whole-root checker, and an actual accepted upstream proof. None of those
completion gates is represented as complete by this search checkpoint.
