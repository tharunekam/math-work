# Align rational cube differences up to an arbitrary scale

Let `(x,y)` run through strictly positive rational solutions of `y³−x³=D` and let `(u,v)` run through a second pool for `F`. If three different lower roots satisfy `x=s·u` at one positive rational scale, the three column entries on each resulting row have cube values `x³, x³+D, x³+s³F`. Provided all nine roots differ, clearing denominators gives a full integral solution of the additive-grid equations. The test checks both signs of each original gap, discards equal shifted columns, and verifies any final grid exactly.

Every scale with at least two shared abscissas yields an equal ordered ratio in the two pools. Sort each pool by its actual rational abscissas. Match all ratios using their units modulo 1,000,003 and 1,000,033 after stripping all factors of the respective prime. Projecting a nonzero rational number to its unit residue is multiplicative, including when its numerator or denominator is divisible by the prime. Compare each hit by cross-multiplication and check all abscissas at the resulting exact scale. The positive scale has no height cutoff. The control run independently counts scaled intersections of 218 oriented pools by forming every quotient directly. It recovers the two common roots 2 and 15 at gaps 721 and 35,929.

| Starting points | Positive rational pairs constructed | Ordered-ratio presentations | Three shared roots |
|---|---:|---:|---:|
| Coprime signed generators through height 150 | 76,547 | 666,718 | 0 |
| Coprime signed generators through height 250 | 176,159 | 954,006 | 0 |
| Four directions of 4,142 primitive specialized strips | 373,258 | 8,377,302 | 0 |
| Eight published elliptic curves of ranks 6–11 | 4,745 | 3,494,082 | 0 |

Each row is a separate cross-pool experiment. The specialized run recovered 12,434 two-root scale alignments. For the published run, 65 explicit independent points on the isogenous curves in the Elkies–Rogers tables give exact rational input on each Fermat cubic. The source verifies the Weierstrass equation, the 3-isogeny and the resulting cubic equation for every input point. It then adds multiples, signed two-generator combinations, and signed three-generator combinations. The largest coordinate in that experiment has 1,759 decimal digits. Source of the published points: https://arxiv.org/abs/math/0403116.

Run `node search.cjs control`, `small150`, `small250`, `special` or `published`. Each command prints the corresponding receipt. The method covers the explicitly generated rational point sets; general rational parameters and other points on their curves remain open.
