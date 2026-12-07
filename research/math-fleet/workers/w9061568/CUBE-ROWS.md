# Logarithmically many rows with complete reuse over the rationals

For any integers d≥s≥2 let m=3^(d−1). There is a rational projective arrangement of N=3m+s lines of maximum intersection multiplicity four with the following properties.

- There are s row lines with no three concurrent.
- The other 3m lines split into three classes of m. On each row all three classes cut out the same m distinct marks, and each class meets every mark once. Different rows have different marks.
- Consequently any class serves as the selected columns. The other 2m lines are precisely the minimum possible number of secondary lines, each meeting all s rows at marked points.
- Exactly sm vertices are fourfold. For any two rows, the bipartite graph of their marks joined by carrier lines is a disjoint union of m/3 copies of the complete bipartite graph K₃,₃.

With d=s, the number of fully covered rows grows as log₃ N, while the number of columns is asymptotic to N/3. This gives straight rational examples of the entire rectangular incidence pattern and maximal reuse in [DENSE-RECTANGLES.md](DENSE-RECTANGLES.md). Their global fourfold density is sm/N², which tends to zero. The extraction from hypothetical positive density would have to exploit additional structure across arrays or in their geometry.

## The finite configuration

In rational projective d-space take the 3^d affine points [1:b₁:⋯:b_d], where each bᵢ is 0, 1, or 2. Include the s points at infinity Eᵢ=[0:eᵢ] corresponding to the first s coordinate directions. A line containing at least two affine points has at most three of them, since a nonconstant coordinate is injective along it. It contains at most one point at infinity. An affine line containing Eᵢ and a cube point is a coordinate fiber with three cube points. A line wholly at infinity contains at most two of the selected Eᵢ, since every triple of different coordinate basis vectors is independent. Thus the only four-point lines are the m coordinate fibers in each of the s chosen directions.

## A rational projection to the plane

Use a matrix with three rows and d+1 columns to map the point representatives to homogeneous plane coordinates. For each linearly independent triple of the original representatives, the determinant of its three images is a nonzero polynomial in the matrix entries. Indeed some matrix sends that triple to the standard basis. For each distinct pair, at least one minor of its two images is likewise a nonzero polynomial; for each individual representative at least one image coordinate is a nonzero polynomial. Choose one such test in each case. Their finite product is nonzero and some rational matrix makes the product nonzero, since the rational field is infinite.

The resulting projective map is defined at all of the chosen points and identifies no two of them. It preserves all original collinear triples by linearity, and the determinant tests exclude all new ones. Fixing any pair on a given image line proves that all points on that line came from a single original line. In particular there are exactly sm four-point lines in the projected configuration and no five-point line.

## Rows and carrier lines

Color the cube points by the sum of their digits modulo three. Each color has m representatives; every coordinate fiber meets all three colors once. In the projective dual of the projected configuration, the duals of the Eᵢ are the s rows, no three concurrent. Each of the three colors gives one carrier class. The m four-point fibers of direction i correspond to m fourfold vertices on row i. A fiber in direction i and one in a different direction j cannot give the same mark: their image line would then contain both Eᵢ,Eⱼ and an affine point, an originally independent triple. On a fixed row the fiber lines are different because the projection preserves noncollinear triples. Thus all sm marks are distinct.

For two chosen row directions i,j fix all d−2 other digits. The nine resulting carrier points connect the three i-fibers and the three j-fibers in all nine ways. The other digit choices partition the carrier points. This proves the asserted K₃,₃ decomposition, with 3^(d−2)=m/3 components. The cycle rank on every row pair is 4m/3. All s rows can therefore share the same 2m secondaries while supporting these two-row cycles.

## An explicit five-row check

For d=s=5 the following integer matrix gives a rational plane realization:

    29492    451141   -41556  -255344   228793   490746
    -207463 -308095  -138391   329896   -62993  -179071
    -280023   30536   198138  -171060  -200674  -197630

Exact homogeneous pair enumeration gives 248 distinct points, 25,090 two-point lines, 1,036 three-point lines, and 405 four-point lines. This gives five rows and three disjoint classes of 81 complete transversals in the dual. The [integer checker](deletion/check_cube_rows.py) tests the entire multiplicity spectrum, the marked sets of each row and carrier class, all pairwise mark disjointness, and the no-three-concurrent row condition.

For comparison with the enumeration, a three-cube-point affine line uses a direction with entries in {−1,0,1}, up to common sign. Along every nonzero direction coordinate it uses 0,1,2 in order or in reverse, and the other coordinates are fixed. Summing over nonempty supports gives (5^d−3^d)/2 three-cube-point lines before adding the centers. After enriching sm of them to four, t₃=(5^d−3^d)/2−sm. Then t₂=binom(N,2)−3t₃−6t₄.
