# A saturated nine-site dihedral family

The distance word is `000012212134546010012221006454345643`. The indices 0, 2, 3 form an equilateral triangle. The six other points form two equilateral triangles, with index sets 1, 5, 7 and 4, 6, 8, on a common concentric circle.

Let ζ be a primitive cube root of unity. After a similarity, put the marked triangle at 1, ζ, ζ². Write its other two triangles as zζʲ and conjugate(z)ζʲ. The index order is 0=1, 1=z, 2=ζ, 3=ζ², 4=conjugate(z), 5=zζ, 6=conjugate(z)ζ, 7=zζ², 8=conjugate(z)ζ². The prescribed unit spokes give |z−1|²=3.

Write x=Re(z) and u=√3 Im(z). Then 3(x−1)²+u²=9. In the order of the seven labels, the squared lengths are

\[
3,\quad 3+3x+u,\quad 3+3x-u,\quad 4u^2/3,\quad 6x+6,\quad (3x-u)^2/3,\quad (3x+u)^2/3.
\]

The three distances to a noncollinear marked triangle determine a point uniquely. The six prescribed profiles to indices 0, 2, 3 are obtained by cyclic permutation and reflection of the profile of point 1. Consequently those symmetries force all six displayed coordinates in every real realization. This proves completeness of the model.

A rational parameter is supplied by D=t²+3, X=t²−6t+3, Y=9−3t², with x=X/D and u=Y/D. All real admissible configurations have finite t. The points with x=1 give coincident orbit sites, including the omitted parameter at infinity. The executable chart clears the common denominator by scaling all coordinates by 2D and uses the positive metric 3Δx²+Δu².

All 36 distance identities were checked exactly as integer polynomial identities. The 36 seven-site subsets each retain all seven labels. At t=2 the squared palette is 1764, 252, 756, 144, 1008, 576, 1296, so this is a real nine-site seven-distance family with distinct sites and labels.

The remaining extension problem asks for five additional sites using one common eighth length, inside the specified fourteen-site subboard. Each new point uses the eighth length because the ambient nineteen-site hypothesis excludes ten sites with seven distances. The full eight-variable observer checks are stored in `six-nine-moving/dihedral-nine/`. The arithmetic chart receipt is from V8. Native Lean integration and the root Lean theorem remain pending.
