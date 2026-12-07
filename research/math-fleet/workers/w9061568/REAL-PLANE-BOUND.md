# Four-point lines in the real plane: a strict improvement of the Melchior bound

Let S be n≥26 distinct real planar points, with no five on one line. Write t₄ for the number of lines containing four points. The following mathematical argument gives

    t₄ ≤ (1/14 − 1/130000) n².

It addresses arbitrary real configurations. The registered Erdős 101 step asks for a bound for every positive ε below 1/14, which remains open in this work. The argument below is a manuscript. The pinned stock Lean checks in the worker folder cover component lemmas.

## 1. Faces in the dual arrangement

Embed the finite sample in the real projective plane and dualize. Its n dual lines have vertices of multiplicities 2, 3 and 4 only. Denote their counts by t₂,t₃,t₄. A fourfold vertex counts one four-point line of S. Every arrangement line has at least (n−1)/3 vertices, since each other vertex on it accounts for at most three of the other lines.

For chambers of boundary length j let pⱼ be their number. The projective arrangement is a cell decomposition into polygons, each with at least three sides. The number of edges is E=2t₂+3t₃+4t₄ and the number of faces is F=1+t₂+2t₃+3t₄ by the Euler characteristic of the real projective plane. Thus the excess boundary length is

    D = Σ_{j≥4} (j−3)pⱼ = 2E−3F = t₂−t₄−3.

There are at most D nontriangular chambers and their total boundary length is at most 4D.

Call a chamber regular if it is a triangle with vertex multiplicities 2,4,4. To count all other chambers, observe that a triangle with two double vertices P,Q has a nontriangular neighbor across PQ. If the two neighboring faces were both triangles, their third vertices would each be the unique meeting of the two other arrangement lines through P and Q. Both directions from P on its other line would reach the same next vertex. That line has at least three vertices, a contradiction. Consequently at most 4D triangular faces have two or more double vertices.

Write Tᵤ for the number of triangular chambers with u double corners. The double vertices supply 4t₂ corners, of which at most 4D are on nontriangles. Since there are at most F triangles, this implies

    T₀ ≤ F−4t₂+4D+T₂+2T₃ ≤ 2t₃+9D.

At most 6t₃ triangles meet a triple vertex. Adding the nontriangles, the bound for T₀, and the triangles with multiple double vertices shows that the sum B of the boundary lengths of *all irregular chambers* satisfies

    B ≤ 4D + 3(13D + 8t₃) = 43D + 24t₃.

## 2. Why the regular part has bounded width

Make each regular face into a right isosceles triangle with hypotenuse one. Give its double vertex angle π/2. Its two quadruple vertices have angles π/4. Shared edges between regular faces have matching lengths. At a fully regular vertex, the four or eight sectors meet to form angle 2π. Remove the irregular chamber interiors and split every boundary vertex into its separate consecutive runs of regular sectors. This yields flat piecewise Euclidean surfaces with boundary. Each regular triangle has area 1/4. Boundary edges have length at most one and there are at most B of them; the number of split boundary vertices is also at most B. Closed boundaryless regular components would contain flat disks as large as needed in their universal covers, which are excluded below.

At any point farther than 4 from the boundary, the exponential map from the Euclidean disk of radius 4 is a local isometry, based at that point and a tangent-frame choice. Straight segments continue through all interior vertices since their full angle is 2π. A path of length less than 4 cannot reach the boundary, so the map exists in every direction. The flat metric has no interior curvature or conjugate points. Equivalently one can use the coupled reflections of the model triangles in the universal cover. The disk map may overlap itself. What matters is that it preserves face identifications and the cycles of edges at each vertex. From one face this traces the usual unit square tiling with both diagonals drawn. The quadruple vertices are its square corners, and the double vertices are its square centers.

Place the center of a five-by-five array of square corners at a nearest lattice vertex to the disk center. This vertex is within 1/√2 of it. All marks lie within a further 2√2 and the connecting segments lie in their convex hull. Thus every mark and segment lies strictly inside the disk of radius 4, with room for its local germs. Opposite germs in a full vertex star map to opposite germs on the same projective arrangement line. On any line of the array, a straight segment of at most four consecutive edges cannot wrap around its projective image, because the arrangement line has at least (n−1)/3 vertices. In particular consecutive marks on any model row or column give distinct marks throughout that row or column. Distinct model rows give distinct arrangement lines by their intersections with a common transversal column, and the same holds for columns. Model rows and columns intersect with different germs. An equality of two marks in different rows and columns would identify one of them with the corresponding cross-position on the first row by uniqueness of its intersection with the second column, also impossible. All 25 marks are distinct. The two three-point diagonal directions are preserved.

The elementary five-by-five grid theorem forces all five row lines through one point, contradicting the multiplicity cap of four. Its proof uses only an affine coordinate normalization, two diagonal slope equations and the fact that a line meets xy=c≠0 at most twice. See [ELEMENTARY-GRID.md](ELEMENTARY-GRID.md). Thus every regular point lies at intrinsic distance at most 4 from the boundary of its regular surface.

## 3. Area and the coefficient

Every regular point has a shortest path to the boundary. A shortest path reaching the interior of a boundary edge is perpendicular to it. The corresponding inward normal segments of lengths at most 4 cover area at most four times the edge length. At a split boundary vertex with sector angle θ, a shortest ray giving the vertex as nearest boundary point must make an angle at least π/2 with each neighboring boundary edge on that side. Otherwise a nearby point of the edge is closer. The eligible angular interval has width at most max(θ−π,0). A boundary quadruple vertex has at most seven regular sectors of angle π/4. A boundary double vertex has at most three of angle π/2. Thus this interval has width at most 3π/4, and polar rays to radius four sweep area at most 6π per split boundary vertex. This is the usual area calculation with unit Jacobian for parallel normal rays and radial Jacobian r for rays from a vertex. Rays ending earlier at the boundary or overlapping other rays only reduce the area of their union. A shortest segment has no other boundary contact before its endpoint. This reasoning also applies in a nonorientable component via local flat coordinates.

Consequently the total regular area is at most (4+6π)B. Each irregular chamber has at least three sides, so there are at most B/3 irregular chambers. With π<22/7 this gives

    F ≤ [4(4+6π)+1/3] B ≤ 3950 (D+3t₃).

Now F≥3t₄, and counting pairs of lines gives

    n(n−1)/2 = t₂+3t₃+6t₄ = 7t₄+3+D+3t₃ ≥ (7+3/3950)t₄+3.

The saving below the coefficient 1/14 is 6/(196·3950+84)=6/774284, which is greater than 1/130000. This concludes the claimed bound. It gives an upper bound for a fixed positive interval of tolerances. Further progress on R22.H2 requires a mechanism that applies when the four-line density is arbitrarily small.

## Context

Melchior's inequality supplies the classical coefficient 1/14 by pair counting. The chamber-distance method here uses that near equality forces many adjacent triangular chambers of type (2,4,4), whereas a sufficiently large straight grid of that type would violate the five-point cap. Green and Tao's triangular-grid lemmas give an alternate obstruction using two cubics. The elementary grid proof supplied here avoids that input. See [Green and Tao, On sets defining few ordinary lines, §4](https://arxiv.org/abs/1208.4714).

The finite patch, wrap bound at n≥26, and angular boundary estimate are independently itemized in [B2-FOOTPRINT-AND-RADIUS.md](B2-FOOTPRINT-AND-RADIUS.md). The Lean declarations in ChamberGap.lean verify the chamber counting and final numerical coefficient given their geometric inputs.
