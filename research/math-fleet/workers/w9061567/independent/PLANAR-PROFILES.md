# Euclidean sharpness examples for the registered eight-pin case

These 5 explicit sets of sixteen points have integer coordinates and no collinear triples. Each satisfies every hypothesis of the H3 problem. For a row with labels `span` and `mode`, every joined witness has that exact difference of endpoint ranks and those exact chain sizes. The two decimal digits of `mode` give the false and true lengths respectively.

Run `node verify-planar-profiles.mjs planar-profiles.json`. The independent verifier uses signed integer determinants, tests every four-point packet, enumerates all triples in every five- and six-set for the monochromatic hypotheses, and enumerates both types of joined witnesses. Current witnesses are below.

| Endpoint span | Chain lengths (false, true) | All endpoint pairs |
| --- | --- | --- |
| 5 | (4, 4) | (10, 15) |
| 5 | (5, 3) | (0, 5) |
| 8 | (4, 4) | (3, 11) |
| 10 | (4, 4) | (5, 15) |
| 11 | (5, 3) | (1, 12) |

The separate [abstract classification](SHARP-SPANS.md) covers all fifteen span/type alternatives for packet colorings.
