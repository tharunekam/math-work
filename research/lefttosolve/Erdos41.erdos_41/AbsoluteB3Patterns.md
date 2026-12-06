# Ordinary B₃ sets as avoidance of 26 affine-invariant patterns

For a set A of natural numbers to be B₃, it is necessary and sufficient to avoid the following 26 equations, at every increasing choice x₁<⋯<xᵣ from A. A vector v represents Σ vᵢxᵢ=0. Each equation individually has an integer witness that avoids all the other 25, including on every smaller subset of that witness.

| Arity | Count | Vectors in increasing-site order |
| --- | ---: | --- |
| 3 | 3 | (1,-3,2) · (1,-2,1) · (2,-3,1) |
| 4 | 8 | (-1,2,-2,1) · (1,-3,1,1) · (1,-2,-1,2) · (1,-1,-2,2) · (1,-1,-1,1) · (1,1,-3,1) · (2,-2,-1,1) · (2,-1,-2,1) |
| 5 | 10 | (-1,1,1,-2,1) · (-1,2,-1,-1,1) · (1,-2,-1,1,1) · (1,-2,1,-1,1) · (1,-1,-2,1,1) · (1,-1,-1,-1,2) · (1,-1,1,-2,1) · (1,1,-2,-1,1) · (1,1,-1,-2,1) · (2,-1,-1,-1,1) |
| 6 | 5 | (-1,1,1,-1,-1,1) · (1,-1,-1,-1,1,1) · (1,-1,-1,1,-1,1) · (1,-1,1,-1,-1,1) · (1,1,-1,-1,-1,1) |

The comparison with the fixed-prefix catalog is exact. There the unknown old sites on the two sides are allowed to vary, leaving 62 patterns. For the absolute characterization every distinct site in the collision is named, and the signed coefficients must sum to zero.

Take two distinct unordered triples of equal sum. Cancel all common elements and let v be their signed multiplicity difference on the remaining distinct sites. Its positive and negative parts have the same sum h≤3. Divide by the common divisor of its coefficients, and orient v so the coefficient at the largest site is positive. Any such relation conversely gives a collision by padding both sides with copies of a common site to triple length. There can be at most six nonzero coefficients. With gⱼ=xⱼ−xⱼ₋₁, Abel summation gives Σvᵢxᵢ=Σⱼ≥₂gⱼΣᵢ≥ⱼvᵢ. Since the last coefficient is positive, at least one proper suffix sum must be negative for a collision. Enumerating the primitive balanced vectors meeting these conditions gives exactly 3, 8, 10, and 5 vectors in arities 3, 4, 5, and 6, and none in arity 2.

For each vector the last and at least one earlier suffix have opposite signs. Choose positive gaps on every index, make the gap at a negative suffix sufficiently large, and then select the last gap so the weighted gap sum is zero. This yields an open portion of its rational hyperplane inside the strictly increasing cone. The equations of each alternative pattern, including those on proper subcollections, cut proper subspaces because the coefficient vectors are primitive, normalized and distinct. A generic rational point followed by denominator clearing therefore gives an integer witness for just the specified pattern. The companion JSON supplies one explicit witness for every pattern.

Equivalently, write the consecutive gaps of an increasing sequence as an infinite word of positive integers. For the chosen r sites, each gⱼ is the sum of one nonempty consecutive block of this word; the r−1 blocks concatenate. Thus the same table tests exact B₃ by signed equations on at most five successive nonempty blocks of gaps. This formulation leaves the open cubic counting question as a growth condition for words avoiding precisely these fixed patterns.

The replay independently compared direct unordered triple-sum collisions to pattern occurrence on all 524,288 subsets of [0,18], including the empty set. Exactly 1,631 subsets are B₃. It also checks that each displayed example hits exactly its specified pattern. The finite validation is native.
