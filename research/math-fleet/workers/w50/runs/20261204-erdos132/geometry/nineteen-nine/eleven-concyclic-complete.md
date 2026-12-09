# Eleven concyclic points force two rare distances at nine lengths

Let A have at least nineteen planar points with at most nine distinct distances. If eleven of its points lie on a common circle, then at least two of its realized distances occur between one and |A| unordered pairs.

The Kneser reduction in eleven-concyclic-reduction.md already handles every relevant regular N-gon on 11 through 19 vertices. It leaves two cosets of the group of sixth roots of unity on the unit circle, containing all six of the first and at least five of the second. Write z=exp(iπ/3), let w be the phase of the second hexagon, and rotate its indexing to make the possibly missing site wz^5. The cases w^12=1 were already included in a regular 12-gon. Otherwise all nine positive squared lengths of the eleven pins are distinct. Three come from the first hexagon, namely 1,3,4. The other six come from one vertex of the second hexagon against the full first one. Their expressions are 2−w z^k−w^(-1)z^(-k). Equality of two such chords with different k would require w² to be a sixth root, while equality with one of the three old chords would make w a sixth root. Therefore every spoke from every point of A to the pins uses these nine values.

## Exact phase projection

Multiply each squared length by w² and call the resulting nine polynomials L. The three fixed sites 1,z²,z⁴ form an equilateral triangle. For an arbitrary observer y select an ordered triple A0,A1,A2 of the L-values at these sites. Adding the three squared-distance equations against their respective cube roots of unity yields

    X = −Σ_(j=0)^2 z^(2j) A_j = 3w²y
    Y = −Σ_(j=0)^2 z^(−2j) A_j = 3w² conjugate(y).

In particular the three-spoke word determines the observer uniquely at each fixed w. Split coordinates for a pin z^a w^e are U=3z^a w^(2+e), V=3z^(−a) w^(2−e), where e=0 or 1. Its squared-spoke matching equation is

    (X−U)(Y−V) − 9w² L = 0.

The checker uses integer polynomial arithmetic with coefficients in Z[z], z²=z−1. Start with the obligatory equation at pin 1 and the prescribed first letter. At each remaining pin take the union of the nine individual polynomial zero sets and intersect with the current allowed sets by polynomial gcd. Pins z² and z⁴ need not be tested again for this necessary filter; all other eight mandatory pins are tested. An identically zero match imposes no restriction. Before inserting a new finite factor take its squarefree part, remove all factors of w^12−1, and retain its gcd with the conjugated coefficient reversal. The last step follows from |w|=1. Removing an initial power of w preserves all physical roots. Constant factors carry no roots. Exact pseudodivision is checked again when testing the final carriers against w^18−1.

Of 729 words, twelve reconstruct actual vertices of the two full hexagons identically. Among the others 565 survive the first equation. After all eleven pin constraints the generic word is the center (all three letters equal the unit squared length). Six more words have finite support. Every one of the four resulting cubic carriers divides w^18−1. Thus unless w is an eighteenth root, A is a subset of the two hexagons and their center, of size at most thirteen. At an eighteenth root the eleven circular anchors lie on a regular 18-gon, for which eleven-regular-rim.mjs proves the only allowed non-rim point is its center. Hence every nineteen-point extension in that case consists of the full regular 18-gon and its center; in fact the diameter and many other chords are rare. Together with the single-orbit cases, this proves the theorem.

The source two-hexagons-nine.cjs and its full JSON output are exact finite arithmetic. The applications of Kneser's theorem and real-plane calibration, together with the finite computations, have no combined Lean receipt.
