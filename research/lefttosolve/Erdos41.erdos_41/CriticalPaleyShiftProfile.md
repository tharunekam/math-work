# A uniform cube-scale family with a simultaneous fixed-shift correlation limit

There are finite positive integer B₃ sets A split into three color classes of size m→∞ and of diameter at most C m³, for an absolute C, for which every 1≤|t|<p is absent from A−A. Here p is a prime with m=(p−1)/3+O(1). Let B(t) denote the number of pairs of colored triple sums differing by t whose triples share a vertex, with one member of each of the three colors in each triple. For this single family,

    (p−3)/4 − 3|t|−4 ≤ B(t)/m ≤ (p−3)/4       (1≤|t|<p).

In particular B(t)/m²→3/4 uniformly throughout every range 1≤|t|≤o(m). This gives a single absolute positive lower bound for m³/diam(A) as the number of simultaneous shifts grows. The finite-window examples in CriticalFixedShiftCells.md approach the larger constant 3/2 with a density bound that depends on the specified window and accuracy.

## Construction

Take any prime p≡3 (mod 4), p>3. Order the (p−1)/2 nonzero quadratic residues in [1,p−1], discard at most the last two to leave 3M cells, and split them in increasing order into three consecutive bands of M cells. Use color pairs 12, 13 and 23 on the bands. Thus each of the three colors receives m=2M vertices.

For each retained quadratic residue s use the opposite field parameters x and −x with x²=s. The moment map is T(x)=(x²/2,x,x³) in Fₚ³. Choose ordinary coordinate representatives u of T(x) in [0,p−1]³. Use the integral vector (s,0,0)−u for T(−x), put one vertex in each of the cell's two colors, and add (2p,2p,2p) to every vertex. Encode these nonnegative coordinates in radix 16p+16 with the square coordinate least significant. Since every digit is less than 4p, there are no carries in any triple sum. Equality of two integer triple sums implies equality of the corresponding three power sums modulo p. Newton's identities in characteristic p>3 recover their unordered parameter triples, including multiplicities. The set is B₃, and its diameter is O(p³)=O(m³).

For 0<|t|<p, an integer difference of t leaves the middle digit unchanged because of the radix and digit bounds, so equal x modulo p would be necessary and the vertices would coincide. Thus t is absent from A−A. Similarly, if two pair sums differ by t, they have equal parameter sums S and equal sums of cubes, but unequal sums of squares, hence different parameter products. The identity a³+b³=S³−3Sab forces S=0. Both pairs must therefore be the two vertices of cells. Their exact integer pair sums differ by the ordinary difference of their cell indices. The common third vertex has m possible values when both cells have the same color pair. There is no pair of colored triples sharing two vertices at this shift. As a result, B(t)/m counts exactly the ordered pairs of retained cells in the same band with ordinary difference t.

For nonzero t modulo p there are exactly (p−3)/4 oriented pairs of nonzero square cells with difference t modulo p. Indeed, u²−v²=t has p−1 solutions via the ordered factors (u−v,u+v). Exactly two solutions have u=0 or v=0, since exactly one of t and −t is square, and each square pair with both entries nonzero has four preimages. For positive t<p, at most t oriented pairs wrap past p, each of the two band boundaries excludes at most t further pairs, and removing at most two cells eliminates at most four incidences. This proves the bound. Sign reversal handles negative t.

The limit permits large normalized shared counts in every fixed-shift recurrence, uniformly through a growing range with cubic density bounded away from zero. The construction gives separate finite sets at each prime and imposes no nesting of their integer vertices across scales.
