# Three rows can reuse every secondary line

Let an arrangement of distinct real projective lines have at most four lines through a point. In an s-by-m array of distinct fourfold row-column marks, the two other lines at each mark are called secondary lines. A secondary line meets at most one mark in each row and column. Thus at least 2m secondary lines are needed when m≥s. For three nonconcurrent rows this bound is attained over the rationals for arbitrarily large m, even when each of the two sets of m secondaries meets all three rows in exactly the same marked sets as the original columns.

## A rational construction

Fix r≥2 and put m=3^r. Let X=Y consist of the nonnegative integers given by r digits from {0,1,2} in base ten, allowing initial zeros. Let Z use the digits {1,2,3} instead. For a sign word σ in {+,−}^r let πσ(x) add one or subtract one modulo three in each digit, as prescribed by σ. These are permutations of X onto Y. For input digits 0,1,2 the sums with the corresponding output digits are respectively (1,3,2) for the plus choice and (2,1,3) for the minus choice. Consequently x↦x+πσ(x) is a bijection from X to Z. There are no carries. Distinct sign words give disjoint sets of ordered pairs (x,πσ(x)).

Choose any three distinct sign words. For their 3m ordered pairs place the rational affine points

    P(x,y) = (4^x, 4^(−y))

in the projective plane, and include the two coordinate points at infinity and the affine origin. Each used vertical line (x fixed as an exponent), horizontal line (y fixed), and line through the origin (x+y fixed) contains exactly three of the 3m points and the appropriate center. These three families give 3m distinct four-point lines.

To check every other line, a triple with two equal first or second coordinates is collinear only on the corresponding vertical or horizontal line. Otherwise all three x values and all three y values of a collinear triple are distinct. The vanishing affine determinant says that the sum of three powers of four with exponents

    x₁−y₂, x₂−y₃, x₃−y₁

equals the sum with exponents

    x₁−y₃, x₂−y₁, x₃−y₂.

After a common integer shift the exponents are nonnegative. Each digit multiplicity is at most three, so uniqueness of base-four expansion gives equality of exponent multisets. The first exponent on the left can equal only x₂−y₁ on the right, since the other two choices would repeat an x or a y. Cycling the argument yields x₁+y₁=x₂+y₂=x₃+y₃. The points lie on a line through the origin. The lines joining pairs of the three centers are coordinate axes or the line at infinity and contain none of the 3m points. Any line through exactly one center belongs to its vertical, horizontal, or radial pencil. This accounts for all lines containing at least three points.

Projective duality now gives 3m+3 rational lines with exactly 3m fourfold vertices and all other vertices double. The center duals are the nonconcurrent rows. Choose the m duals of the first sign word as columns and the other two classes as secondary lines. Every row has m distinct marks, each used by exactly one member of each of the three classes. Marks in distinct rows are distinct because no carrier point lies on a line joining two centers. Thus every secondary line hits exactly three marks, one per row, with all three in different selected columns by uniqueness of the intersection of two lines.

An exact pair enumeration gives 273 double and 27 fourfold vertices for r=2 (30 lines), and 3,000 double and 81 fourfold vertices for r=3 (84 lines). The general number of double vertices is binom(3m+3,2)−18m. The ratio of fourfold vertices to the square of the arrangement size tends to zero.

## What two-row cycle counts detect

Suppose a general s-by-m array uses k≤Cm distinct secondary lines. Write dℓ for the number of marks on secondary line ℓ, so Σdℓ=2sm. If rᵢⱼ counts secondaries meeting both rows i and j, its average over row pairs is

    Σℓ binom(dℓ,2) / binom(s,2) ≥ m(4s/C−2)/(s−1).

This follows by Cauchy–Schwarz on the k degrees. On two fixed rows the m columns give a perfect matching of their m marks on each side. The shared secondaries add rᵢⱼ distinct edges, since two points determine at most one line. This bipartite graph has maximum degree three. Its cycle rank is rᵢⱼ−m plus its number of components. Thus when C<4s/(s+1), some pair has cycle rank at least m[s(4/C−1)−1]/(s−1)+1. In the rational example every row pair has exactly 2m shared secondaries and its graph is three-regular. Linear cycle rank and optimal reuse on three rows are compatible with straight real lines and the multiplicity cap. The obstruction needed for [the positive-density extraction](DENSE-RECTANGLES.md) must use further information, such as more rows or the way different arrays overlap.
