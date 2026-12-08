# The seven- and eight-chord finite six-pin angular hosts

For six cyclic pins and a full eight-distance budget, the ordinary cutoff defines 247 finite regular hosts after including low-period degenerations of the one-parameter sections. Exactly 190 have seven or eight old chord lengths. Their grades already appear in six-circular-high-finite.json and the proof in six-circular-angular-sections.md. The smaller cutoffs can generate additional isolated hosts, since stopping the angular recursion at eight chord classes hides some of their sections. To compare them, regenerate the finite list of each cutoff with the same sixSmallHosts normalization, including all one-parameter specializations at quotient order up to twice the exponent range. Normalize by rotation and by primitive multiplication; the checker runs every primitive multiplier up to sign separately.

| Cutoff | Finite hosts | With at least seven chords | Additional high hosts beyond the ordinary cutoff |
|---|---:|---:|---:|
| 3 | 2 | 0 | 0 |
| 4 | 7 | 0 | 0 |
| 5 | 22 | 0 | 0 |
| 6 | 62 | 0 | 0 |
| 7 | 132 | 70 | 7 |
| 8 | 247 | 190 | 0 |

The seven new pin sets, given as exponents of a primitive regular N-gon, are:

| N | Exponents | Primitive unit grades | Maximum number of compatible off-host noncentral sites |
|---:|---|---:|---:|
| 15 | 0,1,3,9,11,12 | 4 | 0 |
| 16 | 0,1,2,3,6,13 | 4 | 0 |
| 16 | 0,1,3,4,8,12 | 4 | 0 |
| 17 | 0,1,2,3,6,14 | 8 | 0 |
| 18 | 0,1,2,3,6,15 | 3 | 1 |
| 20 | 0,1,3,4,8,16 | 4 | 0 |
| 20 | 0,1,4,8,11,12 | 4 | 0 |

Every one of the seven has exactly seven old chord lengths. A noncentral observer can have at most two of its six spokes at the one possible fresh length. Its coordinates therefore follow by Cramer subtraction from a triple of old pin distances. The existing split-prime injection argument in six-circular-angular-sections.md applies without change. The finite-field grade discards regular-host sites and reserves the center separately. If exactly six sites occupy the marked circle then there are at most eight sites in total in every one of the 197 high finite hosts. If the circle contains a seventh site, use the seven-concyclic theorem.

Run `node verify_six_strict_high_hosts.js` to check the set difference and the seven new Proth-prime receipts, extending the 841 already published unit grades to 872. This list covers the discrete and low-period pieces of the one- and two-ray angular sections across the strict cutoffs and the ordinary eight cutoff. Isolated physical phase pairs in a higher-dimensional angular section are graded in their own torus-host calculations.
