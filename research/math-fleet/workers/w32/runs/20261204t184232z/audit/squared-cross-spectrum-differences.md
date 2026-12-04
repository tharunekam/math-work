# Differences of the squared cross distances

Let A and B be sets of n distinct points each in the real Euclidean plane, with n≥2. Write S={|a−b|² : a∈A, b∈B}. Then

    |S−S| ≥ ceil(n/2).

The finite statement holds whether or not the colors intersect. It concerns the difference set of the actual squared-distance values.

## Counting the collisions of projections

Suppose B determines m different unoriented directions. For each such direction choose one actual ordered pair b,c of distinct B points in that direction. As a ranges through A, the values

    |a−b|² − |a−c|² = 2 a·(c−b) + |b|² − |c|²

belong to S−S. Let E(b,c) count the ordered pairs in A² with the same value. Each diagonal pair contributes to E in all m directions. A distinct pair a,a′ contributes in at most one unoriented direction because its nonzero displacement is orthogonal to exactly one line direction. Therefore the sum of E over the m chosen B pairs is at most mn+n(n−1). For some pair the energy is at most n+n(n−1)/m. Cauchy–Schwarz on the projection fibers shows that the number of distinct values for that pair is at least mn/(m+n−1).

If B is noncollinear, it determines at least n−1 directions. For even n this follows directly from Peter Ungar, “2N Noncollinear Points Determine at Least 2N Directions,” J. Combinatorial Theory A 33 (1982), 343–347, https://doi.org/10.1016/0097-3165(82)90045-0. For odd n≥5 delete a point while retaining a noncollinear triple and apply the even result. A noncollinear triple itself gives three directions. Substitution proves the bound. If B is collinear, a single pin in A sees at least ceil(n/2) squared distances since a circle meets its line at most twice. The difference set of k distinct real values has at least 2k−1 elements. This includes the case n=2.

## Consequence for a positive construction

Any sequence with k=|S|=o(n/√log n) must satisfy |S−S|/k=ω(√log n). If S is contained in a generalized arithmetic progression of rank r and box volume V, then |S−S|≤2^r V, even when the progression parameterization has repetitions. Thus 2^r V≥n/2. In particular, for fixed r a progression of volume O(k) cannot contain the squared palettes of a balanced little-o example. The same pair-count argument with any a-element first set and m actual directions in the second set gives the lower bound am/(a+m−1).

This is an ordinary proof. It supplies a necessary test for a candidate spectrum. The cardinality of the spectrum itself is the objective in Erdős 661.
