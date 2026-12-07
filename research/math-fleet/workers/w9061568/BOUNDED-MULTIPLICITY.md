# Bounded multiplicity near the universal four-rich-line coefficient

This consequence counts **all lines containing at least four points**, including lines containing five or more. Let an n-point real planar set have at most M collinear points, with M≥4 and n≥M(M−1)+2. If L counts its four-rich lines, then

    (504 M + 1)L + 216 M ≤ 36 M n(n−1).

In particular L/n² is at most 1/14 − 1/[14(504 M+1)]. If the ratio L/n² tends to 1/14 along a sequence with n tending to infinity, its maximum collinear multiplicity must tend to infinity. For a fixed density c<1/14 the bound forces a finite lower bound on multiplicity as c approaches 1/14. Erdős–Purdy Problem 102 asks whether the forced multiplicity tends to infinity for every fixed positive c. [Problem statement](https://www.erdosproblems.com/102)

## The arithmetic of higher-multiplicity vertices

Dualize to a projective arrangement of n lines, and write tⱼ for vertices of multiplicity j. Its chamber excess is D=Σ(deg(f)−3)=t₂−3−Σ_{j≥4}(j−3)tⱼ. Euler gives F=1+Σ_{j≥2}(j−1)tⱼ for the face count, hence F≥4L after substituting the expression for t₂. Let

    Y = Σ_{j≥5} [binom(j,2)+j−10] tⱼ,
    X = D + 3t₃ + Y.

Counting unordered pairs gives binom(n,2)=7L+X+3. The total number H of face corners at the vertices of multiplicity at least five is Σ_{j≥5}2j tⱼ≤2Y, because binom(j,2)≥10 for j≥5.

## Squares and their boundaries

Use the (2,4,4) triangular chambers and the good squares of [SQUARE-COUNT.md](SQUARE-COUNT.md). The local square geometry is unaffected by higher-multiplicity vertices, since all four outer vertices of a good square still have multiplicity exactly four. Keep B for the number of irregular face sides, C for their double corners, r for the number of regular triangles at spoiled double centers, and U for exposed good-square sides. Then

    C ≤ 12D+6t₃+H,     B ≤ 3C+6t₃,      r ≤ 3C.

For the first bound, nontriangles have at most 4D sides. A triangle with two or three double corners must face a nontriangle across each double-double side, consuming at most 4D such side occurrences and at most 8D double corners. An irregular triangle with exactly one double corner meets a triple vertex or a vertex of multiplicity at least five. Counting these corners gives at most 6t₃+H additional triangles. For the second bound, the regular triangles contribute one double corner and three sides each. Subtracting three times the total double-corner count from the total face-degree sum gives the exact equality

    B−3C = 6t₃−8D−24−6Σ_{j≥5}(j−4)tⱼ.

The last bound follows by counting the at most three regular sectors of a spoiled double center. Each exposed side borders either an irregular face or a regular triangle with a spoiled center. Each such triangle has just one side with both endpoints quadruple, so U≤B+r. It follows that B+r≤72D+42t₃+12Y≤72X.

Use a rectangle of M rows of squares and only four columns of squares. It has M+1 rows and five columns of marks. The same five columns serve for every row window. Each actual arrangement line has at least ceil((n−1)/(M−1))≥M+1 distinct vertices. Traversing M consecutive square sides does not wrap around this line. The row and column lines in a developed patch are distinct by their intersections with common transversals. Every block of five consecutive rows with the first five columns satisfies the [homogeneous five-by-five theorem](deletion/ProjectiveFiveRows.lean). Its five row lines concur. Consecutive blocks of five rows share at least two distinct lines and therefore have the same concurrence point. All M+1 rows would meet there, contrary to the multiplicity bound.

The comb argument from the four-by-four case works with 4M−1 transitions. A successful tree traversal produces the full patch by the same local eight-sector diamond at each square. An initial frame must therefore fail, and each transition and exposed side accounts for at most two frames. Thus 4G ≤ (4M−1)U. If I denotes the number of irregular chambers, F=4G+r+I and I≤B. We obtain

    4L ≤ F ≤ (4M−1)(B+r)+r+B = 4M(B+r) ≤ 288 M X.

Combining this with n(n−1)=14L+2X+6 proves the displayed inequality. For M=4 the polygon-sector argument, which uses more detailed local charges, gives a stronger coefficient.

## Scope

In particular, when the finite-size hypothesis holds and the density is at least 1/14−η, the maximum multiplicity M satisfies M ≥ [(14η)⁻¹−1]/504. The use of fixed width is what gives a bound proportional to 1/η.

The arithmetic is isolated in [BoundedMultiplicity.lean](BoundedMultiplicity.lean). The variable-size square development and the transfer from the real arrangement to the counts above are manuscript arguments. No submission of a separate registered problem is associated with this corollary.
