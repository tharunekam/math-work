# Nine vertices on a diameter cycle with five distances

Label the vertices in the order obtained by taking two steps at a time around a nine-cycle of diameters. On either side of each pin, the four chord lengths strictly increase. The fourth is the diameter. With exactly five distances there are four possibilities for the single short distance omitted by each forward row. The reverse rows impose strict order on the opposite orientations of the same edges.

There are 19,684 admissible oriented codes. Four constant codes use only four distances. Rotation and reversal give 1,256 remaining orbits. The stored integer certificates cover every one of the 1,256 representatives. A certificate combines mixed 3-by-3 minors of the doubled Gram matrix of actual planar differences. Every minor vanishes in dimension two. Expansion in the five **positive successive gaps between the squared distances**, starting at zero, yields a nonzero polynomial with nonnegative coefficients. This contradicts the vanishing identity.

The generator selects candidate rows modulo 1009 and then solves the rational system by fraction-free elimination. It checks the resulting integer identity again on all 35 cubic-monomial coefficients. The modular prime is used only for choosing rows. There are 15,368 nonzero weighted minors in the complete certificate, at most 35 per orbit. No coefficient weight has more than five decimal digits. Principal minors alone supply certificates on 1,254 of the orbits. Two require mixed minors.

The 40 page files contain the ordered code, the weighted minor indices and the 35 nonnegative coefficients in lexicographic order on triples i≤j≤k from 0 to 4. The first coordinate of each seven-tuple is the common origin, the next three determine the left vectors, and the last three determine the right vectors.

The complete exact JavaScript enumeration and integer identity checks have run. A Lean proof that the physical nine-cycle implies one of these codes, and a kernel check of the integer data, are separate obligations. This receipt records the arithmetic calculation.
