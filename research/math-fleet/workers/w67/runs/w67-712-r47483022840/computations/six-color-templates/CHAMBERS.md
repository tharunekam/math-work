# Diffuse six-color templates

For a tensor on six colors, any value greater than 5/9 would force a simplex maximizer with every weight below 1/3, by the heavy-atom estimate. Multiply such a vector by three. It suffices to prove nonnegativity of the cubic gap on the hypersimplex defined by 0 ≤ yᵢ ≤ 1 and Σyᵢ=3. Working only on this polytope reduces the six-color check to 66 standard simplices for each representative without permuting its labels.

## Coordinates

Put s₀=0 and sᵢ=y₁+⋯+yᵢ, with s₆=3. In the dense open subset where the fractional parts of s₁ through s₅ are distinct and nonzero and 0<yᵢ<1, let pᵢ be the rank of the fractional part of sᵢ. The floor increases by one precisely when consecutive fractional parts decrease. The last fractional part is followed by zero. Therefore p has exactly two internal descents. Conversely fix any permutation with two descents. Choosing ordered fractional parts in the closed unit interval and adding back the descent counts reconstructs a point of the polytope. Consecutive differences are always between zero and one.

The ordered unit simplex has six vertices, obtained by setting the first h ranked fractional parts to zero and the remaining ones to one, for h from zero through five. The six cumulative-difference images are 0/1 vectors with exactly three ones. Every point with that strict ordering belongs to their convex hull, and the finite union of these closed simplices includes all boundary points by density. There are 66 permutations of 1 through 5 with two descents. The relative interiors are disjoint. This is the standard alcoved triangulation of the hypersimplex.

## Certificate format

The table of 41,138 representatives has SHA-256 `13fc337400495453a09b9f89a95a900b6243f9bce33ed43cd9f1a12a83f17f20`. Read a packet in increasing table order. Each row contains exactly 66 consecutive trees, one per permutation in ascending lexicographic order. Byte 0 is a leaf, byte 255 is an unresolved simplex, and byte 1+6p+q for 0≤p<q<6 is followed by the left tree and the right tree. The left child replaces generator p by uₚ+u_q and the right child replaces q by the same ray. A certified leaf has nonnegative trilinear gap on all ordered triples of generators. The ratio tests only choose which rays to split. The producer uses integer-valued coefficients and checks their exact representation range before subdivision.

Each represented template is fully inclusion-maximal, including the repeated-color words. Every legal template extends to at least one such maximal template. Nonnegative color weights and color relabeling preserve the comparison. A global six-color conclusion requires proving every unresolved simplex or otherwise covering its template. The five-color bound and equality proof have their own complete receipts.
