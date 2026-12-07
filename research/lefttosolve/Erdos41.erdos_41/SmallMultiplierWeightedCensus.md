# Exact triangular weights of finite native-gap spectra through 25

For an integer B₃ set A, an integer d≥1 and K≥3, consider S={j∈[1,K]:jd∈A−A}. Assume S contains at least one even integer. Maximize W=Σ_(j∈S)(K+1−j); this is the number of native-gap pairs on the arithmetic test progression of K+1 points. The qualifier on S excludes the all-odd maximum. The existing asymptotic value floor(((K+1)²+2)/5) need not hold on these finite windows.

| K | Maximum W | Number of maximizing spectra |
|--:|--:|--:|
| 3 | 3 | 1 |
| 4 | 7 | 1 |
| 5 | 10 | 1 |
| 6 | 13 | 1 |
| 7 | 16 | 1 |
| 8 | 19 | 3 |
| 9 | 23 | 4 |
| 10 | 28 | 2 |
| 11 | 33 | 3 |
| 12 | 39 | 1 |
| 13 | 45 | 1 |
| 14 | 51 | 1 |
| 15 | 57 | 2 |
| 16 | 64 | 1 |
| 17 | 71 | 1 |
| 18 | 78 | 1 |
| 19 | 85 | 1 |
| 20 | 92 | 1 |
| 21 | 100 | 1 |
| 22 | 108 | 1 |
| 23 | 116 | 3 |
| 24 | 127 | 1 |
| 25 | 136 | 1 |

At K=24 the unique maximizing spectrum is {1,3,5,7,9,11,13,24}. Its weight is 127 and the modulo-five value is 125. At K=25 the unique maximizing spectrum is {1,3,4,9,11,14,15,20,23,24}, with weight 136. The companion JSON includes examples, multiplicities and search counts for each horizon.

## Why the recognition algorithm is exact

For every proposed label s introduce a pair of endpoints (o_s,o_s+s) in normalized free coordinates. Each component of the partial configuration has a free origin and integer offsets. A valid B₃ realization with any d yields such a layout after using units d; origins in distinct components need not have integral separations. An equality between two sites in distinct components, when required, identifies those origins with a specified integer offset.

Reject any partial layout already forcing an unlisted difference from [1,K]. Merge equal sites within each component. List all unordered triples with repetition, encoding a triple by its sorted three component identifiers and the sum of its integer offsets. Two distinct triples with identical codes have equal sums in *every* placement of the current components. B₃ therefore requires the two triples to be equal as unordered site multisets. Branch on the six possible matchings, enforcing the three site identifications. Each consistent branch merges at least two components because the triples of already merged sites within the free layout were different. This proves termination and shows that a true realization survives at least one branch. Choosing an arbitrary one of the six matchings could lose actual configurations.

If no code collision persists, assign the finitely many components consecutive different powers of a large base, with an additional common integer multiplier exceeding six times the largest absolute offset plus K+1. Unique radix expansion of the component multiplicities (digits at most three) implies that any new triple equality would already have equated the codes. All cross-component gaps exceed K. Translation yields a nonnegative integer B₃ set realizing exactly the proposed S at d=1. If desired, append sufficiently distant new single sites inductively while preserving B₃ and avoiding every old bounded gap. This also realizes every maximizing spectrum in an infinite row.

For enumeration, both s and 2s cannot be native: two copies of the edge for s and one reversed edge for 2s would have zero signed sum; equality of the two endpoint triples is impossible since 2(e_b−e_a) is never a single unit incidence difference. An independent component for each edge realizes either complete modulo-five candidate (its signed three-edge cycles reduce to a Schur equality, impossible in {±1} or {±2} mod 5, and unique gap labels prevent two-edge cycles). More explicitly, a triple collision balanced at every component either induces an equality ±s₁±s₂±s₃=0 with at most three directed edges counted with repetition, or cancels trivially. With no positive multiple divisible by 5, any such nontrivial equality is impossible within either indicated residue class. The higher-weight candidate reaches the floor-five value; the exhaustive search also retains at least one actual maximizing row at every K reported, so the initial lower bound can be independently checked by the same recognizer. DFS discards branches only if the sum of every remaining positive weight would still miss the current maximum.

The exact replay in ECMAScript V8 covered 714,680 candidate spectra and 3,686,659 component configurations across K=3,…,25. Replay the included standalone file with Node; optional arguments limit the first and last K. This is an exhaustive native computation with the preceding correctness argument. The general original Erdős statement needs further work.