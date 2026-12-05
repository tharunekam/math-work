# The nearest point beyond the scalar's sphere is exactly seven steps away

For every j≥2 in the family n=3U_j, u=U_j−U_{j−1}, z=uI and D=8j, the distance from z to the complement of the closed identity ball of radius D is exactly **seven**, in both SL₂(Z/n) and its quotient by ±I. Among the 136 signed group elements at distance seven from z, exactly two lie outside that closed ball. They are zT⁷ and zT⁻⁷, each at radius D+1. Among the 68 projective elements at distance seven, exactly their two images lie outside. The whole local distance profile through seven is independent of j after subtracting D.

Here is the full signed profile. Each cell counts neighbors of the central scalar at exact distance r whose distance from the identity differs from D by the column heading.

| r | −7 | −6 | −5 | −4 | −3 | −2 | −1 | 0 | +1 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 1 | 0 |
| 1 | 0 | 0 | 0 | 0 | 0 | 0 | 4 | 0 | 0 |
| 2 | 0 | 0 | 0 | 0 | 0 | 10 | 0 | 1 | 0 |
| 3 | 0 | 0 | 0 | 0 | 14 | 0 | 6 | 0 | 0 |
| 4 | 0 | 0 | 0 | 16 | 0 | 16 | 0 | 0 | 0 |
| 5 | 0 | 0 | 16 | 0 | 26 | 0 | 10 | 0 | 0 |
| 6 | 0 | 16 | 0 | 40 | 0 | 26 | 0 | 2 | 0 |
| 7 | 16 | 0 | 48 | 0 | 52 | 0 | 18 | 0 | 2 |

The result uses a finite, integer-only calculation plus the periodicity argument below. The committed scalar-escape-seven.mjs contains the complete replay. It uses neither a numerical approximation to a shortest distance nor an external solver. Its actual Node output, including the projective table, is in scalar-escape-seven.json.

## Integral distances from a finite list

Use notation from local-conjugacy-and-escape.md. In Γ=PSL₂(Z), put s=S and r₃=ST, so Γ=C₂*C₃. Write a reduced free-product word in syllables 0 for s and 1,2 for r₃,r₃². Matrix words can be converted to this unique normal form by Euclidean row reduction, implemented in normalForm. Given a determinant-one matrix with first column (a,c) and c≠0, choose the integer quotient k truncated toward zero and replace it by S T^(−k) times the matrix. The new first column is (−c,a−kc) with strictly smaller second coordinate in absolute value. The removed prefix is TᵏS projectively. The last upper triangular matrix is projectively a translation, and T=sr₃.

For a reduced word prefix x keep the distances to the endpoints (x,xs) of the s-edge. Beginning with (0,1), the 0 syllable swaps the two endpoints. For the other syllables:
 
* For 1, put y=min(d₀+2,d₁+1) and return (y,y+1).
* For 2, put y=min(d₀+1,d₁+2) and return (y+1,y).

These are graph distances. Each native hexagon has cyclic vertices x,xs,xr₃,xr₃s,xr₃²,xr₃²s. Its three s-edges are the edge pairs in that list. The tree of hexagons forces every path from the starting point to an outgoing edge to enter through the designated incoming s-edge. The shorter of the two routes around this hexagon gives the formulas. Syllables of a reduced word alternate between factors, so the next nonzero syllable always enters the next hexagon; a leading or final s just swaps the appropriate endpoint pair. For a word ending in any syllable, d₀ is the desired distance. As a separate check the replay compares this method with ordinary integral matrix BFS for all 5,162 projective elements at radius at most fourteen.

Directly from the standard B=[[10,3],[3,1]], its reduced syllable block is

    (0,1,0,1,0,1,0,2,0,2,0,2).

It is cyclically reduced. For each traceless-offset calculation below, the replay uses an integral conjugator P of determinant one and the reduced word for P Bʲ P⁻¹g. Let p,q be the syllable lengths of P and P⁻¹g, and m=ceil((p+1)/12), k=ceil((q+1)/12). For j≥m+k+2, reduction at the two boundaries cannot interact. Each external syllable can remove at most one syllable of the adjacent B-run. Thus at least one intact syllable remains between the affected portion and each central full block. Adding another central block changes the metric by exactly eight: a completed block ends in the 2 syllable, so its pair of distances is (x+1,x), and a block takes (1,0) to (9,8). Every subsequent distance update commutes with adding the same constant to both coordinates. Consequently |P Bʲ P⁻¹g|−8j is constant for j≥m+k+2. This is what makes checking finitely many j establish the all-j assertion.

Enumerate all integral X with tr X=3, det X=−1, and entries of absolute value ≤84. Writing d=3−a gives bc=ad+1. There are exactly 272 candidates and none has b=0. For each, the replay produces an actual integral conjugator P, verifying det P=1 and P C P⁻¹=X for C=[[3,1],[1,0]]. It takes P=(Xv,v) where v is searched among the pairs of integers in [−80,80]². This finite range is independently verified to succeed for every listed X. No estimate for unknown conjugators enters this argument.

For each of the 172 distinct projective perturbations g at distance at most seven, compute the minimum of |P Bʲ P⁻¹g|−8j over these 272 conjugators. Taking the largest cutoff over the terms for that g, check each j from two to that cutoff. The largest cutoff anywhere is seven. The minimum is constant for every checked j and therefore at all subsequent j by the block argument. These minima are ≤1, giving actual representatives of z·g of length at most D+1 at every level: each conjugate of Bʲ reduces to uI. This proves the upper estimates before bounding the search for matching lower estimates.

## Why no omitted matrix can shorten a path

For j≥3, n≥360. Choose a shortest lift L of z·g, so |L|≤D+1 by the established upper bound. Choose the sign so M=Lg⁻¹=uI+nX with X integral. The open-word norm inequality gives ∥L∥≤α^(D+2), ∥g⁻¹∥≤α⁸, and αᴰ/n<4. Thus each entry of X has absolute value less than 4α¹⁰+1<84 (already α<1.35). The determinant relation n(det X+1)+u(tr X−3)=0 and gcd(n,u)=1 give tr X=3, since 2·84+3<n; then det X=−1. Every candidate shortest lift was included. The projective matrices of length at most seven in the finite graph are precisely the reductions of the 172 listed matrices; distinct integral projective classes cannot collide here because twice the entry bound 2α⁸ is less than n. The signed ball has 340 distinct matrices by the same argument without quotienting the signs.

For every such g, the projective class of z·g lies outside the translation subgroup: the lower-left entry of g has absolute value below n. If it is zero then g is upper triangular with diagonal ±1, and z·g instead has mixed diagonal ±u. Every projective shortest spelling of z·g contains s, so changing the sign of that occurrence realizes either signed lift with identical length. Applying the projective offsets to the literal signed matrices gives the displayed profile.

For j=2, with n=33,u=10,D=16, the same replay separately enumerates the full projective and signed groups, respectively 15,840 and 31,680 matrices. It checks every individual predicted offset against the independent breadth-first distances. This deals with the one level below the arithmetic cutoff.

The result determines the exact depth of this family of local maxima in the original Cayley graph. It does not claim unimodality of the entire sequence of sphere sizes.
