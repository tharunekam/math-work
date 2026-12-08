# Multiplicative Cayley certificate for the exceptional F27 palette

For d nonzero, all split-norm-d spokes have form (x,d/x), x in F27*. If two spokes have first-coordinate ratio r, their mutual split norm is d(2-r-r^{-1}). Choose generator 6 in the fixed coefficient encoding; the independent explicit power list in the replay contains all 26 nonzero field elements. The compatibility graph of equal-norm spokes is therefore a Cayley graph of the cyclic group Z/26Z. For each of the six d the exact allowed nonzero exponents are:

- 1: {1, 7, 11, 13, 15, 19, 25}
- 3: {3, 9, 13, 17, 23}
- 4: {1, 3, 13, 23, 25}
- 13: {3, 5, 7, 13, 19, 21, 23}
- 20: {1, 9, 13, 17, 25}
- 25: {5, 9, 11, 13, 15, 17, 21}

A triangle translates to exponents 0,k,l with k,l,k-l all in the step set. None of the 222 ordered differences is an allowed step, so these six Cayley graphs are triangle-free. This is a compact independent certificate, not the full finite-palette upper bound. The proof transfers to all physical configurations by the injective Gram quotient in f27-six-palette.md. It removes the need to check the 15,600 triples individually once the cyclic graph identity and small exponent lists are verified.

The existing native gate 48084710242 checks the direct finite-star route. This separate arithmetic certificate does not claim a kernel receipt; no duplicate native gate is launched.
