# Four forced slots exclude the specified tiled cap at C=90

Fix Q, the original eleven-edge motif with translation zero, high sink 10 and the odd quartet (22,25), (26,21), (28,19), (46,1). The remaining high-to-high edges cannot be tiled by any signed integral scales and integer translates of T=(2,−3,−6), G=(1,−2,−3,−6) and H=(−6,7,14,−21). Directed degrees alone give the contradiction.

Write T(p,k), G(p,k) and H(p,k) for the arcs p−kd→p+kd as d runs through the indicated list. In particular, negative k already includes the reverse orientation. For each Q edge (a,b), the raw outgoing offsets are 90−a−8−8j≥0, and incoming offsets are 90−b−8−8j≥0, j≥0. Remove the occupied high tails and heads of the original motif and quartet, and remove outgoing offset 10. Exactly 68 slots remain on each shore. Maximal high offset is 99.

The following initial options are exhaustive by a short finite calculation. For an outgoing slot u and shape element d, a possible tile center is p=u+kd. For an incoming slot use p=u−kd. It suffices to test 1≤|k|≤⌊99/(2 max|d|)⌋, since the two extremes must both be in [0,99]. This gives |k|≤8 for T/G and ≤2 for H. Discard a tile when any one of its directed slots is unavailable. An independent enumeration by whole tiles and an enumeration by this incident-slot formula agree on every option below.

| Required slot | All initial legal tiles containing the slot | Consequence |
|---|---|---|
| Outgoing 1 | G(37,−6) | Forced. Its arcs are 1→73, 19→55, 25→49, 43→31. |
| Outgoing 2 | T(32,−5) | Forced. Its arcs are 2→62, 17→47, 42→22. |
| Outgoing 6 | T(24,−3), T(30,−4) | T(30,−4) reuses incoming 22. Force T(24,−3), whose arcs are 6→42, 15→33, 30→18. |
| Incoming 3 | T(21,3), T(27,4), T(33,5), G(21,3) | These respectively reuse outgoing 15, outgoing 19, incoming 18, outgoing 30. None can be used. |

There is a shorter independent contradiction for the two-shape library T/G. Outgoing 1 still forces G(37,−6). Incoming 91 then needs T(55,−6) or G(55,−6). Both reuse outgoing 19. No branching, rational approximation or solver verdict enters either proof.

The complete initially legal tile counts after subtracting the quartet are 228 T, 202 G and 37 H. Rows that collide with the quartet are absent from these counts. The much larger pre-quartet tile catalogue serves a different purpose. No cycle or routing condition was required here, so the exclusions hold for any upper wiring under the specified pins.

By the independently checked +8 padding identity, a T/G/H degree cover for the very same core, sink and fixed quartet at any smaller admissible C≡90 mod 8 could be padded to one at C=90. These lower-width cases are excluded as well. This implication uses closure of the expanded T/G/H basis and preserves the absolute quartet offsets. It gives no result for larger widths or for other quartets, additional tile shapes, or unrestricted high-to-high arcs.

Run `python cap-review/exact-tile-C90-check.py` to regenerate exact-tile-C90-certificate.json. The receipt lists all incident tiles, selected edges and every conflicting directed slot in each step.
