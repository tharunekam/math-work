# Full-support thirteen-point case of Erdős 19

The exact registered H4 assumes pair coverage and linearity, six to eleven large lines, at least 55 total lines, and a large-line union containing all thirteen vertices. The large-line intersection graph cannot be colored by five colors. The target is a proper thirteen-coloring of the whole family. Its original root advertises $500.

## Six large lines

On six vertices, an intersection graph requiring more than five colors is complete. The deficiency in the number of two-point lines bounds the sum of large-line cardinalities by 21. Each size s from 3 to 5 satisfies 3s ≤ binom(s,2)−1+7. The sum of the costs binom(s,2)−1 is at most 23, since every point pair belongs to exactly one line.

Choose a point v at the intersection of two of the six large lines and write m for the number through v. If m≤5, the pencil of those m lines already repeats at least m−1 incidences. Each of the 6−m other lines contains at least m distinct points of the pencil union, one on each pencil line, by linearity. Adding such a line repeats at least m incidences. For m=2,3,4,5 the total repetition lower bound (m−1)+m(6−m) is 9,11,11,9. Full support then requires at least 22 incidences. Consequently all six lines contain v. Their subsets outside v are disjoint, each has at least two points, and together fill the twelve points other than v. They are six disjoint pairs.

Label the center 12 and the petal tips in pairs (0,1),(2,3),…,(10,11). The six triples have masks 4099,4108,4144,4288,4864,7168. Color each ordinary edge by the sum of its labels modulo 13, and each triple by its two tip labels' sum. A repeated triple/edge color at a tip would force that edge to be the missing pair internal to the same petal. The six triple colors are distinct. Root is verifying the canonical packed color table. The local file develops the universal nonconcurrent incidence bound used to force this model; its Mathlib check is pending.

## Independent enumeration

A full-support adaptation of W9061632's deletion and coloring generator (original clean commit 52ad4521927393529a7bb60ff50a1241f1da6fc1) enumerated 8,666 six-line types with support at most thirteen and pair cost at most 23. Exactly one full-support type requires more than five large-line colors. Its six masks are exactly the pencil above. Among 52,828 seven-line types, 13 full-support types require more than five colors. Their completed families all admit thirteen colors (seven used 11, five used 12, one used 13 under this coloring procedure). The rank-six proof uses the incidence inequality rather than assuming the enumeration complete.

The intended registered reduction gives the exact six-line child and the seven-to-eleven-line remainder. The completed finite witness for rank six and a generic arbitrary pencil relabeling will discharge the first child. The substantive remaining step for the larger ranks is a complete formal classification or direct structural coloring.
