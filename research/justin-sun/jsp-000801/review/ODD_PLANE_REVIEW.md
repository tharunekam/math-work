# Independent odd-plane arithmetic check

The first strategy engine tests whether a rational two-row relation space can
annihilate a vector of five odd integers using its primitive Pluecker vector.
The independent checker here avoids that formula. It computes every reachable
pair of row sums modulo 32, successively allowing each of the five coordinates
to range over all 16 odd residues. Every step is a finite exact set operation.

For the supplied two independent integer rows each coordinate is at most three
in absolute value. A nonzero 2-by-2 minor therefore has absolute value at most
18, and its 2-adic valuation is at most four. Reducing the integer matrix to
Smith normal form shows that modulus 32 detects every obstruction to an odd
integer vector in its rational kernel: it exceeds the 2-power in both nonzero
Smith factors. Odd-prime denominators can be cleared by an odd multiplier,
which preserves all five parities. Equivalently, solve for a pivot pair with
minimal 2-adic determinant valuation, lift a modular odd vector over the
2-local rationals, then clear the odd denominators.

For exclusion alone no lifting argument is required: if the finite checker
finds no odd vector modulo 32, an actual odd integer vector is impossible.
The five feasible outcomes remain candidates; this checker makes no claim
that they admit an 18-point bad set.

The input has 179 orbit representatives from the strategy search. This review
verifies their parity decisions, not the completeness of the preceding orbit
enumeration or the conditional clique and hyperedge arguments. Those require
their separate source and proof review.
