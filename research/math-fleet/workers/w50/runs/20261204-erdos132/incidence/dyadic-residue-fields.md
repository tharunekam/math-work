# Dyadic residue fields and Euclidean distances

Let A be a finite set in the real plane. Write R for the number of lengths occurring on at least one and at most |A| unordered pairs. We seek |A| ≤ 2^R when a uniform scale puts the coordinates in a separated ring whose quotient by two is a field.

## Pairing the digits of a large alphabet

Every nonzero difference δ in an additive group of exponent two gives a fixed-point-free involution x ↦ x+δ. Give the alphabet an arbitrary linear order. The smaller endpoint identifies each pair, and a Boolean bit distinguishes its endpoints. If a length grade determines the parent prefix and this fixed difference, its edges form a disjoint union of complete bipartite graphs. The maximum length in such a grade has at most |A| unordered realizations by the geometric diameter theorem. The bits separate the points, giving |A| ≤ 2^R. All three axiom audits for this argument passed. See `receipts/residue-matching.json`.

## Recovering the first unequal digit

Suppose a coordinate difference is (2^k a, 2^k b) after k matching coordinate residues. Read the residue of the sum of coordinates next, followed by that of the second coordinate. The squared length divided by 2^(2k) reduces to (ā+b̄)^2. If that vanishes, the kernel assumption gives a+b=2c. The squared length then equals 2^(2k+1) times (2c²−2cb+b²), whose residue is b̄². At the first unequal digit this square is nonzero. Cancellation identifies the power of two for equal norms, and injectivity of squaring recovers their common digit difference. All three algebraic theorems passed the Lean kernel in run 47508311999. Two unused-domain warnings received a separate source correction.

Lifting a residue and dividing the remainder by two recursively expands each coordinate. Agreement at every digit would make both coordinate differences divisible by every power of two. A separated ring makes both zero. The geometric composition, including transfer through a faithful real embedding, is under verification.

## The golden quadratic order

The identity φ²=1+φ describes ℤ[φ]. The reduction of X²−X−1 modulo two has no root, so the quotient has four elements. Multiplication by two acts separately on the two integer coefficients. A common denominator clears all rational coefficients in a finite configuration with coordinates a+bφ. The explicit specialization to ℚ(√5) is under kernel verification.
