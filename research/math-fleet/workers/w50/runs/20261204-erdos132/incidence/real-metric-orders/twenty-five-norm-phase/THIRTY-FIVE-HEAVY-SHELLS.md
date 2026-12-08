# Heavy large-support roots with 35 extras

For roots with a heavy digit and six through nine occupied digits, the coarse filter had {"6":[102,2987244,0],"7":[105,21180628,0],"8":[3,428288,0],"9":[2,255744,0]}. Each row gives the number of profiles, the complete weighted placements checked, and the number surviving. Supports six, seven, eight and nine contribute 2,987,244, 21,180,628, 428,288 and 255,744 placements respectively. These four counts use the same weighted two-pin product test as the 34-extra receipt.

The other heavy profiles surviving the elementary outside-bank mass filter have twelve or thirteen occupied digits. Let s denote support, m the heavy digit size and C the upper bound on the total cross-colour count. The results of `heavy-root-two-pin-shell-caps.mjs` are:

|s|m|C|padded portfolios|outside support candidates|coarse rows|survive the capacity sort|
|---:|---:|---:|---:|---:|---:|---:|
|12|27|14|286|72|2|0|
|12|28|14|286|72|21|0|
|13|27|14|286|6|1|0|
|13|28|14|286|6|10|0|
|13|28|15|364|24|2|0|
|13|29|14|286|6|15|0|
|13|30|14|286|6|2|0|

Place the heavy digit at 0. Two pins in distinct nonzero residues force their ordered radii on the heavy sites to be distinct if their directions from 0 are noncollinear, and have multiplicity at most two in the collinear case. This gives the pairwise shell-compatibility graph checked by the executable. For a surviving support, any outside digit with two noncollinear directions to one-hue neighbours has at most one site: two sites would put both neighbour pins on their shared perpendicular bisector, which has only one first residue direction through their common digit. With two distinct neighbour pins, the digit has at most two sites by two-circle intersection, even when the directions are collinear. A single one-hue neighbour at the heavy digit also supplies two distinct pins. These are necessary upper bounds on each outside weight. Sorting them and the requested weights excludes all 53 coarse profiles. The remaining dense small-weight families use separate arguments.